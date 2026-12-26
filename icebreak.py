#!/usr/bin/env python3
"""A snow-covered frozen lake that cracks where you click; the broken pieces tip, bob and float (truecolor half blocks).

Run:       python3 icebreak.py [--force F] [--water calm|breeze] [--seed N] [--reduced-motion]
Snapshot:  python3 icebreak.py --at 3 [same options]   (one plain-text frame; Enter is pressed at t = 0)
Checks:    python3 icebreak.py --selftest | --dump-crack | --dump-session

Keys:  click crack / push / splash · Enter crack near the middle · arrows look around · + - zoom
       [ ] hole size · W water calm/breeze · R freeze it again · Space pause · Q/Esc quit

The PAGE section below is a line-for-line port of the pure code in the three.js page (ThreeJSIceBreak/index.html):
stepPiece, slabFrom, polyArea, iceCrack, inPoly, polyBox, segsCross, polysOverlap, cellOverOpenWater, the edge
texture's random bubbles, crackAt, drawSeg, addWall, breakOut, push, resetLake, tap, the Enter key, the panel and
frame(), plus the three.js r170 Vector3/Quaternion methods they call. checks/js-twin.mjs runs the page's own code
and compares every value.
"""
import argparse
import base64
import json
import math
import os
import random
import re
import select
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
import zlib

try:
    import termios
    import tty
except ImportError:  # non-POSIX: run without keyboard or mouse controls
    termios = tty = None

CONTROL = False      # --selftest-control: the water drag pushes instead of damping, so the checks must fail


def lehmer(seed):
    """The seeded rand of the page's checks (hole-check.mjs): s = seed % 2147483647 || 1, then s * 16807 % 2147483647."""
    s = seed % 2147483647 or 1

    def rand():
        nonlocal s
        s = (s * 16807) % 2147483647
        return s / 2147483647
    return rand


def js_round(x):
    """Math.round: halves go up."""
    return math.floor(x + 0.5)


# ================================ JS MATH ================================
# The floating pieces are touchy: each column's wet depth is clamped, so a last-bit difference moves a column across
# the clamp and the two runs drift apart (the first build of this port differed by 1.3e-9 m after 148 frames because
# CPython's math.hypot and V8's Math.hypot round differently in the last bit). So the PAGE code calls these instead of
# math.*: Math.hypot exactly as V8 computes it (a Kahan sum, bit-identical to node's), and fdlibm's sin and cos (V8's
# own algorithms). checks/js-twin.mjs installs the same fdlibm sin and cos into the page's Math.
def _words(x):
    b = struct.unpack("<Q", struct.pack("<d", x))[0]
    hi = b >> 32
    return (hi - (1 << 32) if hi & 0x80000000 else hi), b & 0xFFFFFFFF


def _from_words(hi, lo):
    return struct.unpack("<d", struct.pack("<Q", ((hi & 0xFFFFFFFF) << 32) | (lo & 0xFFFFFFFF)))[0]


def js_hypot(a, b):
    """V8's Math.hypot for two arguments: normalise by the larger, Kahan-sum the squares."""
    a, b = abs(a), abs(b)
    if a != a or b != b:
        return math.inf if math.inf in (a, b) else math.nan
    mx = a if a > b else b
    if mx == math.inf:
        return math.inf
    if mx == 0:
        return 0.0
    s = comp = 0.0
    for v in (a, b):
        n = v / mx
        summand = n * n - comp
        pre = s + summand
        comp = (pre - s) - summand
        s = pre
    return math.sqrt(s) * mx


_S1, _S2, _S3, _S4, _S5, _S6 = (-1.66666666666666324348e-01, 8.33333333332248946124e-03, -1.98412698298579493134e-04,
                                2.75573137070700676789e-06, -2.50507602534068634195e-08, 1.58969099521155010221e-10)
_C1, _C2, _C3, _C4, _C5, _C6 = (4.16666666666666019037e-02, -1.38888888888741095749e-03, 2.48015872894767294178e-05,
                                -2.75573143513906633035e-07, 2.08757232129817482790e-09, -1.13596475577881948265e-11)


def _k_sin(x, y, iy):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix < 0x3E400000 and int(x) == 0:
        return x
    z = x * x
    v = z * x
    r = _S2 + z * (_S3 + z * (_S4 + z * (_S5 + z * _S6)))
    if iy == 0:
        return x + v * (_S1 + z * r)
    return x - ((z * (0.5 * y - v * r) - y) - v * _S1)


def _k_cos(x, y):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix < 0x3E400000 and int(x) == 0:
        return 1.0
    z = x * x
    r = z * (_C1 + z * (_C2 + z * (_C3 + z * (_C4 + z * (_C5 + z * _C6)))))
    if ix < 0x3FD33333:
        return 1.0 - (0.5 * z - (z * r - x * y))
    qx = 0.28125 if ix > 0x3FE90000 else _from_words(ix - 0x00200000, 0)
    iz = 0.5 * z - qx
    a = 1.0 - qx
    return a - (iz - (z * r - x * y))


_NPIO2_HW = [0x3FF921FB, 0x400921FB, 0x4012D97C, 0x401921FB, 0x401F6A7A, 0x4022D97C, 0x4025FDBB, 0x402921FB,
             0x402C463A, 0x402F6A7A, 0x4031475C, 0x4032D97C, 0x40346B9C, 0x4035FDBB, 0x40378FDB, 0x403921FB,
             0x403AB41B, 0x403C463A, 0x403DD85A, 0x403F6A7A, 0x40407E4C, 0x4041475C, 0x4042106C, 0x4042D97C,
             0x4043A28C, 0x40446B9C, 0x404534AC, 0x4045FDBB, 0x4046C6CB, 0x40478FDB, 0x404858EB, 0x404921FB]
_INVPIO2 = 6.36619772367581382433e-01
_PIO2_1, _PIO2_1T = 1.57079632673412561417e+00, 6.07710050650619224932e-11
_PIO2_2, _PIO2_2T = 6.07710050630396597660e-11, 2.02226624879595063154e-21
_PIO2_3, _PIO2_3T = 2.02226624871116645580e-21, 8.47842766036889956997e-32


def _rem_pio2(x):
    """x = n pi/2 + y0 + y1 for |x| up to 2^19 pi/2 (fdlibm's medium-size reduction)."""
    hx = _words(x)[0]
    ix = hx & 0x7FFFFFFF
    if ix < 0x4002D97C:
        if hx > 0:
            z = x - _PIO2_1
            if ix != 0x3FF921FB:
                y0 = z - _PIO2_1T
                return 1, y0, (z - y0) - _PIO2_1T
            z -= _PIO2_2
            y0 = z - _PIO2_2T
            return 1, y0, (z - y0) - _PIO2_2T
        z = x + _PIO2_1
        if ix != 0x3FF921FB:
            y0 = z + _PIO2_1T
            return -1, y0, (z - y0) + _PIO2_1T
        z += _PIO2_2
        y0 = z + _PIO2_2T
        return -1, y0, (z - y0) + _PIO2_2T
    if ix > 0x413921FB:
        return None                     # past 2^19 pi/2: never reached by the page's angles
    t = abs(x)
    n = int(t * _INVPIO2 + 0.5)
    fn = float(n)
    r = t - fn * _PIO2_1
    w = fn * _PIO2_1T
    if n < 32 and ix != _NPIO2_HW[n - 1]:
        y0 = r - w
    else:
        j = ix >> 20
        y0 = r - w
        i = j - ((_words(y0)[0] >> 20) & 0x7FF)
        if i > 16:
            t = r
            w = fn * _PIO2_2
            r = t - w
            w = fn * _PIO2_2T - ((t - r) - w)
            y0 = r - w
            i = j - ((_words(y0)[0] >> 20) & 0x7FF)
            if i > 49:
                t = r
                w = fn * _PIO2_3
                r = t - w
                w = fn * _PIO2_3T - ((t - r) - w)
                y0 = r - w
    y1 = (r - y0) - w
    if hx < 0:
        return -n, -y0, -y1
    return n, y0, y1


def js_sin(x):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return _k_sin(x, 0.0, 0)
    if ix >= 0x7FF00000:
        return x - x
    red = _rem_pio2(x)
    if red is None:
        return math.sin(x)
    n, y0, y1 = red
    n &= 3
    if n == 0:
        return _k_sin(y0, y1, 1)
    if n == 1:
        return _k_cos(y0, y1)
    if n == 2:
        return -_k_sin(y0, y1, 1)
    return -_k_cos(y0, y1)


def js_cos(x):
    ix = _words(x)[0] & 0x7FFFFFFF
    if ix <= 0x3FE921FB:
        return _k_cos(x, 0.0)
    if ix >= 0x7FF00000:
        return x - x
    red = _rem_pio2(x)
    if red is None:
        return math.cos(x)
    n, y0, y1 = red
    n &= 3
    if n == 0:
        return _k_cos(y0, y1)
    if n == 1:
        return -_k_sin(y0, y1, 1)
    if n == 2:
        return -_k_cos(y0, y1)
    return _k_sin(y0, y1, 1)


# ================================ PAGE (port of index.html's pure code) ================================

# ---------- three.js r170: the Vector3 and Quaternion methods the page calls, same operation order ----------
class V3:
    __slots__ = ("x", "y", "z")

    def __init__(self, x=0.0, y=0.0, z=0.0):
        self.x, self.y, self.z = x, y, z

    def set(self, x, y, z):
        self.x, self.y, self.z = x, y, z
        return self

    def set_y(self, y):
        self.y = y
        return self

    def copy(self, v):
        self.x, self.y, self.z = v.x, v.y, v.z
        return self

    def clone(self):
        return V3(self.x, self.y, self.z)

    def add(self, v):
        self.x += v.x
        self.y += v.y
        self.z += v.z
        return self

    def sub(self, v):
        self.x -= v.x
        self.y -= v.y
        self.z -= v.z
        return self

    def add_scaled_vector(self, v, s):
        self.x += v.x * s
        self.y += v.y * s
        self.z += v.z * s
        return self

    def multiply_scalar(self, s):
        self.x *= s
        self.y *= s
        self.z *= s
        return self

    def divide_scalar(self, s):
        return self.multiply_scalar(1 / s)

    def length(self):
        return math.sqrt(self.x * self.x + self.y * self.y + self.z * self.z)

    def lerp(self, v, alpha):
        self.x += (v.x - self.x) * alpha
        self.y += (v.y - self.y) * alpha
        self.z += (v.z - self.z) * alpha
        return self

    def cross_vectors(self, a, b):
        ax, ay, az = a.x, a.y, a.z
        bx, by, bz = b.x, b.y, b.z
        self.x = ay * bz - az * by
        self.y = az * bx - ax * bz
        self.z = ax * by - ay * bx
        return self

    def apply_quaternion(self, q):
        vx, vy, vz = self.x, self.y, self.z
        qx, qy, qz, qw = q.x, q.y, q.z, q.w
        tx = 2 * (qy * vz - qz * vy)
        ty = 2 * (qz * vx - qx * vz)
        tz = 2 * (qx * vy - qy * vx)
        self.x = vx + qw * tx + qy * tz - qz * ty
        self.y = vy + qw * ty + qz * tx - qx * tz
        self.z = vz + qw * tz + qx * ty - qy * tx
        return self


class Q4:
    __slots__ = ("x", "y", "z", "w")

    def __init__(self, x=0.0, y=0.0, z=0.0, w=1.0):
        self.x, self.y, self.z, self.w = x, y, z, w

    def set_from_axis_angle(self, axis, angle):
        half_angle = angle / 2
        s = js_sin(half_angle)
        self.x = axis.x * s
        self.y = axis.y * s
        self.z = axis.z * s
        self.w = js_cos(half_angle)
        return self

    def multiply_quaternions(self, a, b):
        qax, qay, qaz, qaw = a.x, a.y, a.z, a.w
        qbx, qby, qbz, qbw = b.x, b.y, b.z, b.w
        self.x = qax * qbw + qaw * qbx + qay * qbz - qaz * qby
        self.y = qay * qbw + qaw * qby + qaz * qbx - qax * qbz
        self.z = qaz * qbw + qaw * qbz + qax * qby - qay * qbx
        self.w = qaw * qbw - qax * qbx - qay * qby - qaz * qbz
        return self

    def premultiply(self, q):
        return self.multiply_quaternions(q, self)

    def length(self):
        return math.sqrt(self.x * self.x + self.y * self.y + self.z * self.z + self.w * self.w)

    def normalize(self):
        ln = self.length()
        if ln == 0:
            self.x = self.y = self.z = 0.0
            self.w = 1.0
        else:
            ln = 1 / ln
            self.x = self.x * ln
            self.y = self.y * ln
            self.z = self.z * ln
            self.w = self.w * ln
        return self


def clamp(value, lo, hi):
    """THREE.MathUtils.clamp: Math.max(min, Math.min(max, value))."""
    m = hi if hi < value else value
    return lo if lo > m else m


# ---------- physics: floating ice (index.html lines 154-208) ----------
RHO_ICE, RHO_SNOW, RHO_WATER, G = 917, 300, 1000, 9.8          # line 159
ICE_T, SNOW_T = 0.12, 0.015                                    # line 160
T = ICE_T + SNOW_T
AREAL = RHO_ICE * ICE_T + RHO_SNOW * SNOW_T                    # line 161: kg per m^2 of ice sheet
WATER_Y = -(T - AREAL / RHO_WATER)                             # line 162: the unbroken sheet floats with its top at y = 0
LIN_DRAG, ANG_DRAG = 1.6, 2.4                                  # line 163
UP = V3(0, 1, 0)                                               # line 164
_a, _b, _p, _f, _q = V3(), V3(), V3(), V3(), Q4()              # line 165


class Body:
    """A loose piece: the page's `{ mesh, ...slab, pos, quat, vel, ang }` (the mesh is the outline it was cut from)."""
    __slots__ = ("cx", "cz", "area", "mass", "inertia", "cols", "local", "poly", "pos", "quat", "vel", "ang")

    def __init__(self, slab, poly, pos, quat, vel, ang):
        self.cx, self.cz, self.area, self.mass, self.inertia = slab["cx"], slab["cz"], slab["area"], slab["mass"], slab["inertia"]
        self.cols, self.local, self.poly = slab["cols"], slab["local"], poly
        self.pos, self.quat, self.vel, self.ang = pos, quat, vel, ang


def step_piece(b, dt):
    """Lines 166-191. The column loop is the page's, with three.js's applyQuaternion, lerp, sub and crossVectors
    written out in place (the same operations in the same order, so the same bits) because it runs 4 x pieces x
    columns times a frame."""
    force = V3(0, -b.mass * G, 0)
    torque = V3()
    col_area = b.area / len(b.cols)
    q = b.quat
    qx, qy, qz, qw = q.x, q.y, q.z, q.w
    px, py, pz = b.pos.x, b.pos.y, b.pos.z
    vy_a, vy_b = -T / 2, T / 2
    fy = force.y
    tqx, tqy, tqz = torque.x, torque.y, torque.z
    for c in b.cols:
        vx, vz = c[0], c[1]
        # _a.set(c[0], -T / 2, c[1]).applyQuaternion(b.quat).add(b.pos): the bottom of the column
        tx = 2 * (qy * vz - qz * vy_a)
        ty = 2 * (qz * vx - qx * vz)
        tz = 2 * (qx * vy_a - qy * vx)
        ax = (vx + qw * tx + qy * tz - qz * ty) + px
        ay = (vy_a + qw * ty + qz * tx - qx * tz) + py
        az = (vz + qw * tz + qx * ty - qy * tx) + pz
        # _b.set(c[0], T / 2, c[1]).applyQuaternion(b.quat).add(b.pos): the top of the column (ty does not depend on y)
        tx = 2 * (qy * vz - qz * vy_b)
        tz = 2 * (qx * vy_b - qy * vx)
        bx = (vx + qw * tx + qy * tz - qz * ty) + px
        by = (vy_b + qw * ty + qz * tx - qx * tz) + py
        bz = (vz + qw * tz + qx * ty - qy * tx) + pz
        span = by - ay                                   # Math.max(_b.y - _a.y, 1e-6)
        if not span > 1e-6 and span == span:
            span = 1e-6
        wet = clamp(WATER_Y - ay, 0, span)
        if wet <= 0:
            continue
        lift = RHO_WATER * G * col_area * wet * (T / span)   # a tilted column still holds T of ice
        s = wet / span / 2                               # _p.copy(_a).lerp(_b, wet / span / 2).sub(b.pos)
        ppx = (ax + (bx - ax) * s) - px
        ppy = (ay + (by - ay) * s) - py
        ppz = (az + (bz - az) * s) - pz
        fy += lift                                       # force.y += lift
        # torque.add(_f.crossVectors(_p, UP).multiplyScalar(lift)), UP = (0, 1, 0)
        tqx += (ppy * 0 - ppz * 1) * lift
        tqy += (ppz * 0 - ppx * 0) * lift
        tqz += (ppx * 1 - ppy * 0) * lift
    force.y = fy
    torque.set(tqx, tqy, tqz)
    force.add_scaled_vector(b.vel, (LIN_DRAG if CONTROL else -LIN_DRAG) * b.mass)
    torque.add_scaled_vector(b.ang, -ANG_DRAG * b.inertia)
    b.vel.add_scaled_vector(force, dt / b.mass)
    b.ang.add_scaled_vector(torque, dt / b.inertia)
    b.pos.add_scaled_vector(b.vel, dt)
    w = b.ang.length()
    if w > 1e-9:
        _q.set_from_axis_angle(_f.copy(b.ang).divide_scalar(w), w * dt)
        b.quat.premultiply(_q).normalize()


def slab_from(outline):
    """Lines 193-208: a piece's mass, area and moment of inertia from its outline (x, z) about its centroid."""
    a = cx = cz = 0
    n = len(outline)
    for i in range(n):
        x1, z1 = outline[i]
        x2, z2 = outline[(i + 1) % n]
        cr = x1 * z2 - x2 * z1
        a += cr
        cx += (x1 + x2) * cr
        cz += (z1 + z2) * cr
    a /= 2
    cx /= 6 * a
    cz /= 6 * a
    area = abs(a)
    local = [[x - cx, z - cz] for x, z in outline]
    r2 = 0
    for x, z in local:
        r2 += x * x + z * z
    r2 /= len(local)
    mass = AREAL * area
    return {"cx": cx, "cz": cz, "area": area, "mass": mass, "inertia": mass * (r2 / 2 + (T * T) / 12),
            "cols": local + [[0, 0]], "local": local}


# ---------- cracks (lines 210-342) ----------
def poly_area(poly):
    a = 0
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        a += x1 * y2 - x2 * y1
    return a / 2


def ice_crack(px, pz, hole_r, rand):
    """Lines 222-297: jagged spokes out from the tap, joined near it by partial jagged rings; the cells inside the
    outer ring, every crack line, and the outer ring (the hole's outline)."""
    spokes = 8 + math.floor(rand() * 6)
    K = 3 + math.floor(rand() * 3)
    base = rand() * math.pi * 2
    angles = []
    for i in range(spokes):
        angles.append(base + ((i + (rand() - 0.5) * 0.6) / spokes) * math.pi * 2)
    seg = 0.12

    def jag(a, b):
        dx, dy = b[0] - a[0], b[1] - a[1]
        ln = js_hypot(dx, dy)
        n = min(8, math.floor(ln / seg))
        out = [a]
        for s in range(1, n):
            t = s / n
            off = (rand() - 0.5) * (ln / n) * 0.5
            out.append([a[0] + dx * t - (dy / ln) * off, a[1] + dy * t + (dx / ln) * off])
        out.append(b)
        return out

    pt = []
    for a in angles:
        row = [[px, pz]]
        for k in range(1, K + 1):
            r = hole_r * math.pow(k / K, 1.2) * (1 + (rand() - 0.5) * 0.3 if k == K else 1 + (rand() - 0.5) * 0.15)
            row.append([px + js_cos(a) * r, pz + js_sin(a) * r])
        pt.append(row)
    spoke_edge, ring_edge, ring_kept = [], [], []
    for i in range(spokes):
        j = (i + 1) % spokes
        spoke_edge.append([])
        ring_edge.append([None])
        ring_kept.append([False])
        # Spokes start straight from the tap: there they are too close together to wiggle without crossing.
        for k in range(K):
            spoke_edge[i].append([pt[i][0], pt[i][1]] if k == 0 else jag(pt[i][k], pt[i][k + 1]))
        for k in range(1, K + 1):
            ring_edge[i].append(jag(pt[i][k], pt[j][k]))
            ring_kept[i].append(k == K or rand() < 0.65)

    def follow(poly, line):
        for s in range(1, len(line)):
            poly.append(line[s])

    def rev(line):
        return line[::-1]

    cells, lines = [], []
    for i in range(spokes):
        j = (i + 1) % spokes
        k0 = 0
        for k1 in range(1, K + 1):
            if not ring_kept[i][k1]:
                continue
            poly = [pt[i][k0]]
            for k in range(k0, k1):
                follow(poly, spoke_edge[i][k])
            follow(poly, ring_edge[i][k1])
            for k in range(k1 - 1, k0 - 1, -1):
                follow(poly, rev(spoke_edge[j][k]))
            if k0 > 0:
                follow(poly, rev(ring_edge[i][k0]))
            poly.pop()
            cells.append(poly)
            k0 = k1
        for k in range(K):
            lines.append(spoke_edge[i][k])
        for k in range(1, K + 1):
            if ring_kept[i][k]:
                lines.append(ring_edge[i][k])
        # The crack runs on into the solid ice, wandering, sometimes forking.
        a, p = angles[i], pt[i][K]
        length = hole_r * (0.6 + rand() * 1.8)
        run = [p]
        for s in range(8):
            a += (rand() - 0.5) * 0.4
            p = [p[0] + js_cos(a) * (length / 8), p[1] + js_sin(a) * (length / 8)]
            run.append(p)
            if s == 3 and rand() < 0.4:
                ba = a + (-1 if rand() < 0.5 else 1) * (0.35 + rand() * 0.4)
                bl = length * (0.2 + rand() * 0.3)
                lines.append(jag(p, [p[0] + js_cos(ba) * bl, p[1] + js_sin(ba) * bl]))
        lines.append(run)
    outline = [pt[0][K]]
    for i in range(spokes):
        follow(outline, ring_edge[i][K])
    outline.pop()
    return {"cells": cells, "lines": lines, "outline": outline}


def in_poly(x, z, poly):
    inside = False
    j = len(poly) - 1
    for i in range(len(poly)):
        xi, zi = poly[i]
        xj, zj = poly[j]
        if (zi > z) != (zj > z) and x < ((xj - xi) * (z - zi)) / (zj - zi) + xi:
            inside = not inside
        j = i
    return inside


def poly_box(poly):
    x0 = z0 = math.inf
    x1 = z1 = -math.inf
    for x, z in poly:
        if x < x0:
            x0 = x
        if x > x1:
            x1 = x
        if z < z0:
            z0 = z
        if z > z1:
            z1 = z
    return [x0, z0, x1, z1]


def segs_cross(p, q, r, s):
    """Proper crossing only: touching along an edge or at a corner is not a crossing."""
    def side(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return (side(p, q, r) > 0) != (side(p, q, s) > 0) and (side(r, s, p) > 0) != (side(r, s, q) > 0)


def polys_overlap(a, b):
    ba, bb = poly_box(a), poly_box(b)
    if ba[0] > bb[2] or bb[0] > ba[2] or ba[1] > bb[3] or bb[1] > ba[3]:
        return False
    for x, z in a:
        if in_poly(x, z, b):
            return True
    for x, z in b:
        if in_poly(x, z, a):
            return True
    for i in range(len(a)):
        p, q = a[i], a[(i + 1) % len(a)]
        for j in range(len(b)):
            if segs_cross(p, q, b[j], b[(j + 1) % len(b)]):
                return True
    return False


def cell_over_open_water(poly, open_water):
    for h in open_water:
        if polys_overlap(poly, h):
            return True
    return False


# ---------- light, water, the snow-covered ice: the numbers the page's code uses (lines 349-426) ----------
SUN_RAW = (0.8135, 0.2655, 0.5174)     # line 351: the brightest 0.05% of the HDR, normalized
EYE = 1.7                               # line 372: the photo was taken about this high above the ice
WATER_R = 6.6                           # line 405
ZONE, TILE, CRACK_PX, MASK_PX = 16, 2, 2048, 1024     # line 420
FADE_IN, FADE_OUT = 6.8, 7.9            # line 426: metres from the middle


def to_crack_px(x, z):                  # line 424
    return [((x / ZONE) + 0.5) * CRACK_PX, ((z / ZONE) + 0.5) * CRACK_PX]


def to_mask_px(x, z):                   # line 425
    return [((x / ZONE) + 0.5) * MASK_PX, ((z / ZONE) + 0.5) * MASK_PX]


def edge_bubbles(rand):
    """Lines 500-514, the broken edge's canvas (64 x 256): returns snowRows and the 300 bubbles and streaks frozen into
    the ice as (alpha, x, y, w, h). They are the page's first 1500 Math.random calls, made when the page loads."""
    snow_rows = js_round((SNOW_T / T) * 256)
    rects = []
    for _ in range(300):
        alpha = 0.15 + rand() * 0.35
        x = rand() * 64
        y = rand() * (256 - snow_rows)
        w = 1 + rand() * 2
        h = 1 + rand() * 4
        rects.append((alpha, x, y, w, h))
    return snow_rows, rects


# ---------- breaking, input, panel and the frame loop (lines 534-795) ----------
MAX_PIECES, TAP_R, PIECE_R = 420, 4.6, 6.3     # line 538
CRACK_SPEED = 6                                # line 771: metres per second the cracks run out


class Growth:
    """One crack being revealed: the page's `{ segs, drawn, t, cells, outline, x, z, holeR }` (+ broken)."""
    __slots__ = ("segs", "drawn", "t", "cells", "outline", "lines", "x", "z", "hole_r", "broken")

    def __init__(self, segs, cells, outline, lines, x, z, hole_r):
        self.segs, self.drawn, self.t = segs, 0, 0
        self.cells, self.outline, self.lines = cells, outline, lines
        self.x, self.z, self.hole_r, self.broken = x, z, hole_r, False


def push(b, p, dv):
    """Lines 648-654: a downward push of size dv at world point p: the piece sinks a little and tips."""
    J = V3(0, -dv * b.mass, 0)
    b.vel.add_scaled_vector(J, 1 / b.mass)
    r = p.clone().sub(b.pos)
    b.ang.add_scaled_vector(V3().cross_vectors(r, J), 1 / b.inertia)


class Page:
    """The page's state after its script has run: settings, pieces, holes, walls, growing, the water uniforms, `last`.
    `rand` is the page's Math.random. Canvas drawing is kept as records (strokes, mask fills) for the renderer, and so are the crack canvas's uploads."""

    def __init__(self, rand, now=0.0, still=False):
        self.rand = rand
        self.snow_rows, self.bubbles = edge_bubbles(rand)   # the edge canvas is drawn when the page loads
        self.settings = {"force": 1}                         # line 535
        self.pieces, self.holes, self.walls = [], [], []     # line 536
        self.growing = []                                    # line 537
        self.water_speed = 0.2                               # line 750
        self.distortion = 0.5                                # water's distortionScale (line 410)
        self.water_time = 0.0                                # water.material.uniforms.time
        self.last = now                                      # line 772: performance.now() at load
        self.still = still                                   # reduceMotion.matches
        self.strokes = []                                    # crackX strokes: [ax, ay, bx, by, lineWidth, alpha]
        self.mask_fills = []                                 # maskX polygons cut, in mask pixels
        self.dirty = [CRACK_PX, CRACK_PX, 0, 0]              # line 551: x0, y0, x1, y1 drawn on since the last upload
        self.uploads = []                                    # what upload_cracks sent: [x0, y0, w, h, texture x, texture y]
        self.hint_gone = False
        self.crack_version = 0                               # crackTex uploads: needsUpdate or upload_cracks
        self.hole_version = 0                                # maskTex.needsUpdate

    def crack_at(self, x, z):                                # lines 540-549
        rand = self.rand
        hole_r = (0.55 + rand() * 0.35) * self.settings["force"]
        c = ice_crack(x, z, hole_r, rand)
        segs = []
        for ln in c["lines"]:
            for s in range(len(ln) - 1):
                segs.append((ln[s], ln[s + 1], js_hypot(ln[s][0] - x, ln[s][1] - z)))
        segs.sort(key=lambda sg: sg[2])                      # stable, as V8's Array.prototype.sort
        self.growing.append(Growth(segs, c["cells"], c["outline"], c["lines"], x, z, hole_r))
        self.hint_gone = True

    def draw_seg(self, s):                                   # lines 552-564
        ax, ay = to_crack_px(*s[0])
        bx, by = to_crack_px(*s[1])
        pad = 7                                              # half the 11 px stroke with its round cap, plus antialiasing
        dirty = self.dirty
        dirty[0] = max(0, min(dirty[0], math.floor(min(ax, bx)) - pad))
        dirty[1] = max(0, min(dirty[1], math.floor(min(ay, by)) - pad))
        dirty[2] = min(CRACK_PX, max(dirty[2], math.ceil(max(ax, bx)) + pad))
        dirty[3] = min(CRACK_PX, max(dirty[3], math.ceil(max(ay, by)) + pad))
        self.strokes.append([ax, ay, bx, by, 11, 0.22])      # water soaking out into the snow
        self.strokes.append([ax, ay, bx, by, 2.6, 0.95])

    def upload_cracks(self):                                 # lines 572-582: only the dirty rectangle goes to the GPU
        x0, y0, x1, y1 = self.dirty
        w, h = x1 - x0, y1 - y0
        self.dirty = [CRACK_PX, CRACK_PX, 0, 0]
        if w <= 0 or h <= 0:
            return
        self.uploads.append([x0, y0, w, h, x0, CRACK_PX - y0 - h])   # crackTex is flipped: row 0 is the canvas's bottom
        self.crack_version += 1

    def add_wall(self, outline, before):                     # lines 583-606
        pos, uv, idx, edges = [], [], [], []
        bottom = WATER_Y - 0.02
        n = len(outline)
        for i in range(n):
            p, q = outline[i], outline[(i + 1) % n]
            mx, mz = (p[0] + q[0]) / 2, (p[1] + q[1]) / 2
            if any(in_poly(mx, mz, h) for h in before):
                continue
            ln = js_hypot(q[0] - p[0], q[1] - p[1])
            k = len(pos) // 3
            pos += [p[0], 0, p[1], q[0], 0, q[1], p[0], bottom, p[1], q[0], bottom, q[1]]
            uv += [0, 0, ln, 0, 0, -bottom / T, ln, -bottom / T]
            idx += [k, k + 2, k + 1, k + 1, k + 2, k + 3]
            edges.append((p, q))
        if not idx:
            return
        self.walls.append({"pos": pos, "uv": uv, "index": idx, "edges": edges})

    def break_out(self, g):                                  # lines 607-647
        before = self.holes[:]
        opened = 0
        force = self.settings["force"]
        for poly in g.cells:
            if any(js_hypot(px, pz) > PIECE_R for px, pz in poly):
                continue
            if cell_over_open_water(poly, before):
                continue                                     # already open water there
            self.holes.append(poly)
            opened += 1
            self.mask_fills.append([to_mask_px(px, pz) for px, pz in poly])
            slab = slab_from(poly)
            if slab["area"] < 0.004:
                continue                                     # a sliver: open water, but no piece of its own
            if len(self.pieces) >= MAX_PIECES:
                continue
            # Pieces near the tap are pushed down on the side nearest it, so they tip; all drift apart a little.
            d = js_hypot(slab["cx"] - g.x, slab["cz"] - g.z)
            near = max(0, 1 - d / (g.hole_r * 1.2))
            out = [(slab["cx"] - g.x) / d, (slab["cz"] - g.z) / d] if d > 1e-4 else [0, 0]
            b = Body(slab, poly, V3(slab["cx"], -T / 2, slab["cz"]), Q4(),
                     V3(out[0] * 0.06, -0.3 * near * force, out[1] * 0.06), V3())
            push(b, V3(g.x, 0, g.z).lerp(b.pos, 0.6), 0.22 * near * force)
            self.pieces.append(b)
        if opened:
            self.add_wall(g.outline, before)
        self.hole_version += 1

    def reset_lake(self):                                    # lines 655-661
        self.pieces, self.holes, self.walls = [], [], []
        self.growing.clear()
        self.strokes, self.mask_fills, self.uploads = [], [], []     # clearIce()
        self.crack_version += 1
        self.hole_version += 1

    def tap(self, hit, hit_pt):
        """Lines 708-725. `hit` is the raycast's first piece hit as (piece, point) or None; `hit_pt` is where the ray
        meets the ice plane y = 0, or None when it does not (raycaster.ray.intersectPlane)."""
        if hit is not None:
            push(hit[0], hit[1], 0.5)
            return
        if hit_pt is None:
            return
        if js_hypot(hit_pt.x, hit_pt.z) > TAP_R:
            return
        if any(in_poly(hit_pt.x, hit_pt.z, h) for h in self.holes):
            # Open water: a splash rocks the nearby pieces.
            for b in self.pieces:
                d = js_hypot(b.pos.x - hit_pt.x, b.pos.z - hit_pt.z)
                if d < 1.2:
                    push(b, hit_pt.clone().set_y(b.pos.y), 0.22 * (1 - d / 1.2))
            return
        self.crack_at(hit_pt.x, hit_pt.z)

    def key_enter(self):                                     # lines 726-733
        for _tries in range(20):
            x = (self.rand() - 0.5) * 5
            z = (self.rand() - 0.5) * 5
            if not any(in_poly(x, z, h) for h in self.holes):
                self.crack_at(x, z)
                break

    def set_force(self, value):                              # lines 745-748: Number(forceIn.value)
        self.settings["force"] = float(value)

    def set_water(self, name):                               # lines 751-758
        breeze = name == "breeze"
        self.distortion = 1.8 if breeze else 0.5
        self.water_speed = 0.7 if breeze else 0.2

    def frame(self, now):                                    # lines 773-794 (controls.update and render outside)
        dt = min((now - self.last) / 1000, 1 / 20)
        self.last = now
        still = self.still
        paint = False
        growing = self.growing
        for i in range(len(growing) - 1, -1, -1):
            g = growing[i]
            g.t += dt
            reach = math.inf if still else g.t * CRACK_SPEED
            while g.drawn < len(g.segs) and g.segs[g.drawn][2] <= reach:
                self.draw_seg(g.segs[g.drawn])
                g.drawn += 1
                paint = True
            if not g.broken and (g.drawn >= len(g.segs) or reach > g.hole_r * 1.3):
                self.break_out(g)
                g.broken = True
            if g.drawn >= len(g.segs):
                growing.pop(i)
        if paint:
            self.upload_cracks()
        sub = 4
        for _k in range(sub):
            for b in self.pieces:
                step_piece(b, dt / sub)
        if not still:
            self.water_time += dt * self.water_speed
        return dt

# ============================================ END PAGE ============================================


# ---------- the look: the page's light, tone mapping and textures (lines 147-151, 349-532) ----------
EXPOSURE = 1.0                                  # line 149: ACESFilmicToneMapping, exposure 1
SUN_COLOR, SUN_INTENSITY = 0xFFE0C2, 1.3        # line 387
WATER_COLOR, WATER_SUN_COLOR = 0x0A1A22, 0xFFE8D0   # lines 409-410 (Water's sunColor and waterColor)
SKY_Y = EYE - 0.05                              # line 384: the surroundings' centre; their floor is at y = -0.05
SKY_FLOOR_R = EYE * 400 / (EYE * 1.5)           # GroundedSkybox(photo, EYE, 400): flat out to radius 400 * 2/3
SLUSH_TINT, SLUSH_ROUGH = (0.38, 0.46, 0.52), 0.22   # lines 460-461: wet snow along the cracks
EDGE_COAT = 0.7                                 # line 522: clearcoat on the broken edges
EDGE_ICE_DEEP, EDGE_ICE_TOP, EDGE_SNOW = 0x1F3D47, 0x6F9FA8, 0xEEF3F6   # lines 506, 512
EDGE_BUBBLE, EDGE_WET, EDGE_WET_A = (220, 240, 245), (160, 190, 200), 0.6   # lines 509, 513
TEX_DIR_REL = "../../ThreeJS/ThreeJSIceBreak/textures"
# Baked data (--bake-textures): the visible band of the 4k lake photo (all the way round, -15..+25 degrees, 1.5 px per
# degree), the 1k HDR box-filtered to 64 x 32 (RGBE), one 2 m snow tile at 64 x 64, the water normals at 128 x 128.
PHOTO_W, PHOTO_H, PHOTO_EL0, PHOTO_EL1 = 540, 60, -15.0, 25.0
ENV_W, ENV_H = 64, 32
SNOW_N, WAVES_N = 64, 128


def srgb_to_linear(v):
    return v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4


def linear_to_srgb(v):
    """three.js's sRGB transfer, clamped to 0..1."""
    v = 0.0 if v < 0 else 1.0 if v > 1 else v
    return v * 12.92 if v <= 0.0031308 else math.pow(v, 0.41666) * 1.055 - 0.055


def hex_linear(c):
    return tuple(srgb_to_linear(((c >> s) & 255) / 255) for s in (16, 8, 0))


def aces(r, g, b):
    """three.js r170 ACESFilmicToneMapping at EXPOSURE, then sRGB: display values 0..1."""
    k = EXPOSURE / 0.6
    r, g, b = r * k, g * k, b * k
    r, g, b = (0.59719 * r + 0.35458 * g + 0.04823 * b, 0.07600 * r + 0.90834 * g + 0.01566 * b,
               0.02840 * r + 0.13383 * g + 0.83777 * b)

    def fit(v):
        return (v * (v + 0.0245786) - 0.000090537) / (v * (0.983729 * v + 0.4329510) + 0.238081)
    r, g, b = fit(r), fit(g), fit(b)
    return (linear_to_srgb(1.60475 * r - 0.53108 * g - 0.07367 * b), linear_to_srgb(-0.10208 * r + 1.10813 * g - 0.00605 * b),
            linear_to_srgb(-0.00327 * r - 0.07276 * g + 1.07602 * b))


# Linear radiance to a display byte through the ACES curve, one channel at a time (exact along grey; the snow, ice
# and water here are all close to grey).
LUT_SCALE, LUT_SIZE = 1024, 1024 * 12
LUT = [aces(v, v, v)[0] * 255 for v in ((i + 0.5) / LUT_SCALE for i in range(LUT_SIZE))]
LUT_MAX = LUT_SIZE - 1
SRGB_LIN = [srgb_to_linear(i / 255) for i in range(256)]


def decode_hdr(raw):
    """Radiance .hdr with new-style RLE scanlines (what RGBELoader reads) to (W, H, RGBE bytes, rows top to bottom)."""
    end = raw.index(b"\n\n") + 2
    nl = raw.index(b"\n", end)
    dims = raw[end:nl].split()
    if len(dims) != 4 or dims[0] != b"-Y" or dims[2] != b"+X":
        raise ValueError("unsupported HDR orientation %r" % raw[end:nl])
    H, W = int(dims[1]), int(dims[3])
    pos, data = nl + 1, bytearray(W * H * 4)
    for y in range(H):
        if raw[pos] != 2 or raw[pos + 1] != 2 or ((raw[pos + 2] << 8) | raw[pos + 3]) != W:
            raise ValueError("scanline %d is not new-style RLE" % y)
        pos += 4
        for c in range(4):
            x, base = 0, y * W * 4 + c
            while x < W:
                n = raw[pos]
                pos += 1
                if n > 128:
                    n -= 128
                    data[base + x * 4:base + (x + n) * 4:4] = bytes([raw[pos]]) * n
                    pos += 1
                else:
                    data[base + x * 4:base + (x + n) * 4:4] = raw[pos:pos + n]
                    pos += n
                x += n
    return W, H, data


def rgbe_float(r, g, b, e):
    """RGBELoader's decode: byte * 2^(e - 128) / 255."""
    if e == 0:
        return 0.0, 0.0, 0.0
    s = math.pow(2.0, e - 128.0) / 255.0
    return r * s, g * s, b * s


def float_rgbe(r, g, b):
    m = max(r, g, b)
    if m < 1e-30:
        return (0, 0, 0, 0)
    e = math.frexp(m)[1]                       # m / 2^e in [0.5, 1), so every byte stays <= 255
    s = 255 / math.pow(2.0, e)
    return (min(255, int(r * s + 0.5)), min(255, int(g * s + 0.5)), min(255, int(b * s + 0.5)), e + 128)


def pack(data, filter_width, row_bytes):
    """PNG's Sub filter (each byte minus the one filter_width before it in the row), zlib, base64, 100-char lines."""
    out = bytearray(len(data))
    for i in range(len(data)):
        out[i] = (data[i] - data[i - filter_width]) & 255 if i % row_bytes >= filter_width else data[i]
    text = base64.b64encode(zlib.compress(bytes(out), 9)).decode()
    return "\n".join(text[i:i + 100] for i in range(0, len(text), 100))


def unpack(text, filter_width, row_bytes):
    data = bytearray(zlib.decompress(base64.b64decode("".join(text.split()))))
    for i in range(len(data)):
        if i % row_bytes >= filter_width:
            data[i] = (data[i] + data[i - filter_width]) & 255
    return data


def hdr_sun(W, H, data):
    """The page's hdr-check.mjs: the centre of the brightest 0.05% of the HDR's pixels, as a direction."""
    lum = []
    for i in range(W * H):
        r, g, b = rgbe_float(*data[i * 4:i * 4 + 4])
        lum.append(0.2126 * r + 0.7152 * g + 0.0722 * b)
    cut = sorted(lum)[int(len(lum) * 0.9995)]
    sx = sy = sz = 0.0
    for y in range(H):
        for x in range(W):
            if lum[y * W + x] < cut:
                continue
            phi = ((x + 0.5) / W - 0.5) * 2 * math.pi
            lat = (1 - (y + 0.5) / H - 0.5) * math.pi
            sx += math.cos(lat) * math.cos(phi)
            sy += math.sin(lat)
            sz += math.cos(lat) * math.sin(phi)
    n = math.sqrt(sx * sx + sy * sy + sz * sz)
    return sx / n, sy / n, sz / n


def bake_env(hdr_b64_path):
    """ENV_DATA: the page's 1k HDR (base64 text), box-filtered to ENV_W x ENV_H, RGBE bytes."""
    W, H, data = decode_hdr(base64.b64decode(open(hdr_b64_path, encoding="ascii").read()))
    bx, by = W // ENV_W, H // ENV_H
    env = bytearray()
    for ey in range(ENV_H):
        for ex in range(ENV_W):
            acc = [0.0, 0.0, 0.0]
            for y in range(ey * by, ey * by + by):
                for x in range(ex * bx, ex * bx + bx):
                    o = (y * W + x) * 4
                    p = rgbe_float(data[o], data[o + 1], data[o + 2], data[o + 3])
                    acc[0] += p[0]
                    acc[1] += p[1]
                    acc[2] += p[2]
            env += bytes(float_rgbe(*(v / (bx * by) for v in acc)))
    return env


def read_bmp(path):
    """A 24-bit BMP (what macOS sips writes) to (W, H, RGB bytes, rows top to bottom)."""
    raw = open(path, "rb").read()
    off = struct.unpack_from("<I", raw, 10)[0]
    W, H, _planes, bpp = struct.unpack_from("<iiHH", raw, 18)
    if bpp != 24:
        raise ValueError("%s: %d bits per pixel, expected 24" % (path, bpp))
    top_down, H = H < 0, abs(H)
    stride = (W * 3 + 3) & ~3
    out = bytearray(W * H * 3)
    for y in range(H):
        row = off + (y if top_down else H - 1 - y) * stride
        for x in range(W):
            i = row + x * 3
            o = (y * W + x) * 3
            out[o], out[o + 1], out[o + 2] = raw[i + 2], raw[i + 1], raw[i]
    return W, H, out


def jpg_to_bmp(src, size, tmp):
    """Decode and resize a JPG with macOS sips (bake time only: Python cannot read JPEG)."""
    dst = os.path.join(tmp, os.path.basename(src) + ".bmp")
    subprocess.run(["sips", "-s", "format", "bmp", "-z", str(size[1]), str(size[0]), src, "--out", dst],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return read_bmp(dst)


def box_down(W, H, data, f):
    """Average f x f blocks of an RGB image."""
    w, h = W // f, H // f
    out = bytearray(w * h * 3)
    for y in range(h):
        for x in range(w):
            for c in range(3):
                s = 0
                for yy in range(y * f, y * f + f):
                    base = (yy * W + x * f) * 3 + c
                    for xx in range(f):
                        s += data[base + xx * 3]
                out[(y * w + x) * 3 + c] = (s + f * f // 2) // (f * f)
    return w, h, out


def bake_textures(tex_dir):
    """The data block at the end of this file, from the page's textures folder (needs macOS sips for the JPGs)."""
    with tempfile.TemporaryDirectory() as tmp:
        # The lake photo at 2048 x 1024, then the band the camera can see, area-averaged to PHOTO_W x PHOTO_H.
        W, H, img = jpg_to_bmp(os.path.join(tex_dir, "winter_lake_01_4k.jpg"), (2048, 1024), tmp)
        photo = bytearray()
        for r in range(PHOTO_H):
            el_a = PHOTO_EL1 - r / PHOTO_H * (PHOTO_EL1 - PHOTO_EL0)
            el_b = PHOTO_EL1 - (r + 1) / PHOTO_H * (PHOTO_EL1 - PHOTO_EL0)
            y0, y1 = (90 - el_a) / 180 * H, (90 - el_b) / 180 * H      # image rows run from straight up (0) down
            for c in range(PHOTO_W):
                x0, x1 = c / PHOTO_W * W, (c + 1) / PHOTO_W * W
                acc, wsum = [0.0, 0.0, 0.0], 0.0
                for yy in range(int(y0), min(H, int(math.ceil(y1)))):
                    wy = min(y1, yy + 1) - max(y0, yy)
                    for xx in range(int(x0), min(W, int(math.ceil(x1)))):
                        wgt = wy * (min(x1, xx + 1) - max(x0, xx))
                        o = (yy * W + xx) * 3
                        acc[0] += SRGB_LIN[img[o]] * wgt
                        acc[1] += SRGB_LIN[img[o + 1]] * wgt
                        acc[2] += SRGB_LIN[img[o + 2]] * wgt
                        wsum += wgt
                photo += bytes(int(linear_to_srgb(v / wsum) * 255 + 0.5) for v in acc)
        sw, sh, snow = box_down(*jpg_to_bmp(os.path.join(tex_dir, "snow_02_diff_2k.jpg"), (256, 256), tmp), 4)
        ww, wh, waves = box_down(*jpg_to_bmp(os.path.join(tex_dir, "waternormals.jpg"), (512, 512), tmp), 4)
    if (sw, sh, ww, wh) != (SNOW_N, SNOW_N, WAVES_N, WAVES_N):
        raise ValueError("unexpected texture sizes")
    env = bake_env(os.path.join(tex_dir, "winter_lake_01_1k.hdr.b64.txt"))
    return ('PHOTO_DATA = """\n%s\n"""\nENV_DATA = """\n%s\n"""\nSNOW_DATA = """\n%s\n"""\nWAVES_DATA = """\n%s\n"""\n'
            % (pack(photo, 3, PHOTO_W * 3), pack(env, 4, ENV_W * 4), pack(snow, 3, SNOW_N * 3), pack(waves, 3, WAVES_N * 3)))


class Look:
    """The baked textures and HDR, decoded once, and what the shading needs from them."""

    def __init__(self):
        photo = unpack(PHOTO_DATA, 3, PHOTO_W * 3)
        self.photo = photo                                              # display bytes (the skybox is not tone mapped)
        self.photo_lin = [SRGB_LIN[v] for v in photo]
        env = unpack(ENV_DATA, 4, ENV_W * 4)
        self.env = [rgbe_float(*env[i:i + 4]) for i in range(0, len(env), 4)]
        snow = unpack(SNOW_DATA, 3, SNOW_N * 3)
        self.snow0 = [SRGB_LIN[v] for v in snow]                       # 3.1 cm texels
        self.snow1 = self._mip(self.snow0, SNOW_N, 4)                  # 12.5 cm texels, for pixels further away
        waves = unpack(WAVES_DATA, 3, WAVES_N * 3)
        self.waves = [v / 255 for v in waves]                          # NoColorSpace: raw values, as the shader reads
        # The ambient cube: (1/pi) x the cosine-weighted radiance around +x, -x, +y, -y, +z, -z (what an
        # environment-lit diffuse surface facing that way gives back per unit albedo).
        cube = [[0.0, 0.0, 0.0] for _ in range(6)]
        for ey in range(ENV_H):
            lat = math.pi / 2 - (ey + 0.5) / ENV_H * math.pi
            dw = math.cos(lat) * (2 * math.pi / ENV_W) * (math.pi / ENV_H)
            for ex in range(ENV_W):
                phi = (ex + 0.5) / ENV_W * 2 * math.pi - math.pi
                d = (math.cos(lat) * math.cos(phi), math.sin(lat), math.cos(lat) * math.sin(phi))
                L = self.env[ey * ENV_W + ex]
                for k in range(6):
                    c = d[k // 2] * (1 if k % 2 == 0 else -1) * dw / math.pi
                    if c > 0:
                        for i in range(3):
                            cube[k][i] += L[i] * c
        self.cube = cube
        # Above the photo band, reflections read the HDR, scaled to the photo's level where the two overlap (5..25 deg).
        ph = hd = 0.0
        for r in range(PHOTO_H):
            el = PHOTO_EL1 - (r + 0.5) / PHOTO_H * (PHOTO_EL1 - PHOTO_EL0)
            if el < 5:
                continue
            ce, se = math.cos(math.radians(el)), math.sin(math.radians(el))
            for c in range(0, PHOTO_W, 3):
                u = (c + 0.5) / PHOTO_W * 2 * math.pi
                o = (r * PHOTO_W + c) * 3
                ph += self.photo_lin[o] + self.photo_lin[o + 1] + self.photo_lin[o + 2]
                e = self.env_at(-math.cos(u) * ce, se, -math.sin(u) * ce)
                hd += e[0] + e[1] + e[2]
        self.env_scale = ph / hd if hd else 1.0

    @staticmethod
    def _mip(img, n, f):
        m = n // f
        out = []
        for y in range(m):
            for x in range(m):
                for c in range(3):
                    s = 0.0
                    for yy in range(y * f, y * f + f):
                        for xx in range(x * f, x * f + f):
                            s += img[(yy * n + xx) * 3 + c]
                    out.append(s / (f * f))
        return out

    def ambient(self, n):
        """Diffuse light per unit albedo for a surface with unit normal n (the ambient-cube blend)."""
        out = [0.0, 0.0, 0.0]
        for axis in range(3):
            w = n[axis] * n[axis]
            side = self.cube[axis * 2 + (0 if n[axis] >= 0 else 1)]
            for i in range(3):
                out[i] += side[i] * w
        return out

    def light(self, n):
        """Linear light per unit albedo for normal n: the HDR (scene.environment) plus the sun, Lambert."""
        a = self.ambient(n)
        s = max(0.0, n[0] * SUN[0] + n[1] * SUN[1] + n[2] * SUN[2]) / math.pi
        return [a[i] + SUN_LIN[i] * s for i in range(3)]

    def env_at(self, dx, dy, dz):
        """HDR radiance in a direction (nearest texel of the box-filtered HDR, three.js's equirect mapping)."""
        phi = math.atan2(dz, dx)
        lat = math.atan2(dy, math.sqrt(dx * dx + dz * dz))
        ex = int((phi / (2 * math.pi) + 0.5) * ENV_W) % ENV_W
        ey = min(ENV_H - 1, max(0, int((0.5 - lat / math.pi) * ENV_H)))
        return self.env[ey * ENV_W + ex]

    def photo_at(self, dx, dy, dz, lin=False):
        """The lake photo as GroundedSkybox maps it: direction D from its centre, u = atan2(-Dz, -Dx) / 2pi, rows from
        straight up. Bilinear in the baked band (clamped at its edges). Display bytes, or linear when lin."""
        u = math.atan2(-dz, -dx) / (2 * math.pi)
        el = math.degrees(math.atan2(dy, math.sqrt(dx * dx + dz * dz)))
        fx = (u % 1.0) * PHOTO_W - 0.5
        fy = (PHOTO_EL1 - el) / (PHOTO_EL1 - PHOTO_EL0) * PHOTO_H - 0.5
        fy = 0.0 if fy < 0 else PHOTO_H - 1.0 if fy > PHOTO_H - 1 else fy
        x0 = math.floor(fx)
        y0 = min(PHOTO_H - 2, int(fy))
        wx, wy = fx - x0, fy - y0
        x0 %= PHOTO_W
        x1 = (x0 + 1) % PHOTO_W
        src = self.photo_lin if lin else self.photo
        a, b = (y0 * PHOTO_W + x0) * 3, (y0 * PHOTO_W + x1) * 3
        c, d = a + PHOTO_W * 3, b + PHOTO_W * 3
        return [(src[a + i] * (1 - wx) + src[b + i] * wx) * (1 - wy) + (src[c + i] * (1 - wx) + src[d + i] * wx) * wy
                for i in range(3)]

    def sky_lin(self, dx, dy, dz):
        """Linear sky for a reflected ray: the photo where it was baked, the scaled HDR above, blended over 20..25 deg."""
        el = math.degrees(math.atan2(dy, math.sqrt(dx * dx + dz * dz)))
        if el <= 20:
            return self.photo_at(dx, dy, dz, True)
        e = self.env_at(dx, dy, dz)
        k = self.env_scale
        if el >= PHOTO_EL1:
            return [e[0] * k, e[1] * k, e[2] * k]
        p = self.photo_at(dx, dy, dz, True)
        w = (el - 20) / (PHOTO_EL1 - 20)
        return [p[i] * (1 - w) + e[i] * k * w for i in range(3)]

    def snow(self, x, z, far):
        """Snow 02's colour at world (x, z): one tile per 2 m (line 441); the sheet's and the pieces' UVs agree."""
        if far:
            n, img = SNOW_N // 4, self.snow1
        else:
            n, img = SNOW_N, self.snow0
        o = (int((z * 0.5) % 1.0 * n) % n * n + int((x * 0.5) % 1.0 * n) % n) * 3
        return img[o], img[o + 1], img[o + 2]

    def waves_at(self, u, v):
        """waternormals.jpg, bilinear, repeat wrapping, three's flipY (v = 1 is the image's top row)."""
        n = WAVES_N
        fx = (u % 1.0) * n - 0.5
        fy = ((1 - v) % 1.0) * n - 0.5
        x0, y0 = math.floor(fx), math.floor(fy)
        wx, wy = fx - x0, fy - y0
        x0 %= n
        y0 %= n
        x1, y1 = (x0 + 1) % n, (y0 + 1) % n
        img = self.waves
        a, b, c, d = (y0 * n + x0) * 3, (y0 * n + x1) * 3, (y1 * n + x0) * 3, (y1 * n + x1) * 3
        return [(img[a + i] * (1 - wx) + img[b + i] * wx) * (1 - wy) + (img[c + i] * (1 - wx) + img[d + i] * wx) * wy
                for i in range(3)]


_sl = math.sqrt(SUN_RAW[0] ** 2 + SUN_RAW[1] ** 2 + SUN_RAW[2] ** 2)
SUN = (SUN_RAW[0] / _sl, SUN_RAW[1] / _sl, SUN_RAW[2] / _sl)
SUN_LIN = tuple(SUN_INTENSITY * c for c in hex_linear(SUN_COLOR))
WATER_LIN = hex_linear(WATER_COLOR)
WSUN_LIN = hex_linear(WATER_SUN_COLOR)


def schlick(f0, c):
    m = 1 - c
    m2 = m * m
    return f0 + (1 - f0) * m2 * m2 * m


def edge_profile(snow_rows, bubbles):
    """The broken edge's canvas (lines 500-514) drawn into 64 x 256 sRGB values, then averaged across each row: a
    pixel here is wider than a bubble. Returns linear colours per canvas row, bottom row first: row 0 is the slab's
    bottom (dark lake ice), row 255 its snowy top."""
    ice_rows = 256 - snow_rows
    deep, top, snow = [[((c >> s) & 255) for s in (16, 8, 0)] for c in (EDGE_ICE_DEEP, EDGE_ICE_TOP, EDGE_SNOW)]
    img = []
    for y in range(256):
        if y < ice_rows:
            t = (y + 0.5) / ice_rows
            img.append([[deep[i] + (top[i] - deep[i]) * t for i in range(3)] for _ in range(64)])
        else:
            img.append([list(snow) for _ in range(64)])

    def rect(x, y, w, h, col, a):                  # fillRect with the canvas's coverage antialiasing
        for yy in range(max(0, int(y)), min(256, int(math.ceil(y + h)))):
            cy = min(y + h, yy + 1) - max(y, yy)
            for xx in range(max(0, int(x)), min(64, int(math.ceil(x + w)))):
                k = a * cy * (min(x + w, xx + 1) - max(x, xx))
                px = img[yy][xx]
                for i in range(3):
                    px[i] = px[i] * (1 - k) + col[i] * k
    for alpha, x, y, w, h in bubbles:
        rect(x, y, w, h, EDGE_BUBBLE, alpha)
    rect(0, 256 - snow_rows - 2, 64, 3, EDGE_WET, EDGE_WET_A)
    # With flipY the canvas's top row (0) is the slab's bottom, so canvas rows already run bottom to top here.
    return [[SRGB_LIN[min(255, int(sum(px[i] for px in img[y]) / 64 + 0.5))] for i in range(3)] for y in range(256)]


# ---------- the camera: OrbitControls (three.js r170 addon) as the page sets it up (lines 664-672) ----------
FOV, NEAR = 45, 0.05                                   # line 350: PerspectiveCamera(45, aspect, 0.05, 2000)
CAM_START = (-2.2, 2.3, 5.6)                           # line 672
MIN_DIST, MAX_DIST, MIN_POLAR, MAX_POLAR = 2.5, 10, 0.4, 1.38    # lines 667-670
DAMPING = 0.05                                         # enableDamping (line 665), OrbitControls' dampingFactor
ZOOM_STEP = 0.95                                       # one wheel notch: 0.95 ^ zoomSpeed
EPS_STOP = 1e-5                                        # rad: damping that small is snapped to rest (no rebuilds)


class Orbit:
    """OrbitControls.update() for what the page uses: rotate with damping, dolly, polar and distance limits, no pan."""

    def __init__(self):
        x, y, z = CAM_START
        self.radius = math.sqrt(x * x + y * y + z * z)
        self.theta = math.atan2(x, z)
        self.phi = math.acos(max(-1.0, min(1.0, y / self.radius)))
        self.d_theta = self.d_phi = 0.0
        self.scale = 1.0
        self.update()

    def rotate_left(self, angle):
        self.d_theta -= angle

    def rotate_up(self, angle):
        self.d_phi -= angle

    def dolly(self, s):
        self.scale *= s

    def drag(self, dx_px, dy_px, height_px):
        """A pointer drag of (dx, dy) pixels on a picture height_px tall: rotateSpeed 1, as OrbitControls."""
        self.rotate_left(2 * math.pi * dx_px / height_px)
        self.rotate_up(2 * math.pi * dy_px / height_px)

    def update(self):
        self.theta += self.d_theta * DAMPING
        self.phi += self.d_phi * DAMPING
        self.phi = max(MIN_POLAR, min(MAX_POLAR, self.phi))
        self.phi = max(1e-6, min(math.pi - 1e-6, self.phi))         # Spherical.makeSafe
        self.radius = max(MIN_DIST, min(MAX_DIST, self.radius * self.scale))
        self.scale = 1.0
        self.d_theta *= 1 - DAMPING
        self.d_phi *= 1 - DAMPING
        if abs(self.d_theta) < EPS_STOP:
            self.d_theta = 0.0
        if abs(self.d_phi) < EPS_STOP:
            self.d_phi = 0.0
        sp = math.sin(self.phi)
        self.pos = (self.radius * sp * math.sin(self.theta), self.radius * math.cos(self.phi), self.radius * sp * math.cos(self.theta))


class Cam:
    """A camera at `pos` looking at the target (0, 0, 0), world up +y, as camera.lookAt does."""

    def __init__(self, pos, view):
        self.p = pos
        fx, fy, fz = -pos[0], -pos[1], -pos[2]
        n = math.sqrt(fx * fx + fy * fy + fz * fz)
        self.f = (fx / n, fy / n, fz / n)
        rx, rz = -self.f[2], self.f[0]                       # f x (0, 1, 0)
        n = math.sqrt(rx * rx + rz * rz)
        self.r = (rx / n, 0.0, rz / n)
        f, r = self.f, self.r
        self.u = (r[1] * f[2] - r[2] * f[1], r[2] * f[0] - r[0] * f[2], r[0] * f[1] - r[1] * f[0])
        self.sx = 1 / (view.tv * view.aspect)
        self.sy = 1 / view.tv

    def ray(self, ax, ay):
        f, r, u = self.f, self.r, self.u
        dx, dy, dz = f[0] + r[0] * ax + u[0] * ay, f[1] + r[1] * ax + u[1] * ay, f[2] + r[2] * ax + u[2] * ay
        n = math.sqrt(dx * dx + dy * dy + dz * dz)
        return dx / n, dy / n, dz / n


class View:
    """Per terminal size: the picture size in pixels and the per-pixel camera-space ray offsets. Half width traces
    every other column and shows each pixel twice."""

    def __init__(self, cols, rows, half=False):
        self.cols, self.rows, self.half = cols, rows, half
        self.PW, self.PH = (cols + 1) // 2 if half else cols, rows * 2
        self.aspect = cols / (rows * 2)                     # the picture's shape: each cell is two square pixels
        self.tv = math.tan(math.radians(FOV) / 2)
        self.AX = [((px + 0.5) / self.PW * 2 - 1) * self.tv * self.aspect for px in range(self.PW)]
        self.AY = [(1 - (py + 0.5) / self.PH * 2) * self.tv for py in range(self.PH)]
        self.pix = 2 * self.tv / self.PH                     # radians per pixel


INF = float("inf")
CRACK_N0, CRACK_N1 = 256, 64                                # the crack canvas, kept at 6.25 cm and 25 cm per texel
HOLE_CELL = 0.5                                             # m: the grid that finds the holes near a point


class Layer:
    """Everything that holds still while the camera does: rays, where they meet the sheet and the water, the
    surroundings, the snow under each pixel."""

    def __init__(self, look, view, cam):
        PW, PH = view.PW, view.PH
        n = PW * PH
        ex, ey, ez = cam.p
        f, r, u = cam.f, cam.r, cam.u
        self.DX, self.DY, self.DZ = [0.0] * n, [0.0] * n, [0.0] * n
        self.BG = [None] * n                    # the surroundings (display bytes, as the photo is not tone mapped)
        self.sheet = []                         # (i, xs, zs, ts, alpha, far)
        self.water = {}                         # i -> (xw, zw, tw)
        self.alb = {}                           # i -> snow colour (linear)
        lift = 1 + 1e-6                         # polygonOffset: the sheet loses a depth tie with a piece's top
        half_zone = ZONE / 2
        pix = view.pix
        sqrt, snow, photo_at = math.sqrt, look.snow, look.photo_at   # bound once: this loop runs per pixel
        DXs, DYs, DZs, BG, sheet, water, alb = self.DX, self.DY, self.DZ, self.BG, self.sheet, self.water, self.alb
        i = 0
        for py in range(PH):
            ay = view.AY[py]
            for px in range(PW):
                ax = view.AX[px]
                dx, dy, dz = f[0] + r[0] * ax + u[0] * ay, f[1] + r[1] * ax + u[1] * ay, f[2] + r[2] * ax + u[2] * ay
                nn = 1 / sqrt(dx * dx + dy * dy + dz * dz)
                dx, dy, dz = dx * nn, dy * nn, dz * nn
                DXs[i], DYs[i], DZs[i] = dx, dy, dz
                alpha = 0.0
                if dy < -1e-9:
                    ts = -ey / dy
                    xs, zs = ex + dx * ts, ez + dz * ts
                    if -half_zone <= xs <= half_zone and -half_zone <= zs <= half_zone:
                        rr = sqrt(xs * xs + zs * zs)
                        alpha = 1.0 if rr <= FADE_IN else 0.0 if rr >= FADE_OUT else 1 - (rr - FADE_IN) / (FADE_OUT - FADE_IN)
                    if alpha >= 0.02:                       # alphaTest 0.02 (line 489)
                        far = ts * pix / max(-dy, 0.02) > 0.06
                        sheet.append((i, xs, zs, ts * lift, alpha, far))
                        alb[i] = snow(xs, zs, far)
                        tw = (WATER_Y - ey) / dy
                        xw, zw = ex + dx * tw, ez + dz * tw
                        if xw * xw + zw * zw <= WATER_R * WATER_R:
                            water[i] = (xw, zw, tw)
                if alpha < 1:
                    # GroundedSkybox (line 382): flat ground at y = -0.05 out to 2/3 of its radius, sphere beyond.
                    D = None
                    if dy < -1e-9:
                        tf = (-0.05 - ey) / dy
                        gx, gz = ex + dx * tf, ez + dz * tf
                        if gx * gx + gz * gz < SKY_FLOOR_R * SKY_FLOOR_R:
                            D = (gx, -0.05 - SKY_Y, gz)
                    if D is None:
                        D = (dx, dy, dz)
                    BG[i] = photo_at(*D)
                i += 1
        self.refl = [None] * n                  # the water's mirror image per pixel, filled in when first needed

    def reflection(self, look, i):
        v = self.refl[i]
        if v is None:
            v = self.refl[i] = look.sky_lin(self.DX[i], abs(self.DY[i]), self.DZ[i])
        return v


class CrackRaster:
    """The page's crack canvas (2048 px over the 16 m square) as slush per texel at two resolutions, painted from the
    strokes drawSeg records: source-over red at the stroke's alpha, the line's width box-filtered over the texel."""

    def __init__(self):
        self.c0 = [0.0] * (CRACK_N0 * CRACK_N0)
        self.c1 = [0.0] * (CRACK_N1 * CRACK_N1)

    def paint(self, strokes):
        """Paint strokes (canvas pixels); return the world box (x0, z0, x1, z1) they touched, or None."""
        if not strokes:
            return None
        n0, s = CRACK_N0, CRACK_PX / CRACK_N0        # s canvas px per texel
        c0 = self.c0
        bx0 = by0 = n0
        bx1 = by1 = -1
        for ax, ay, bx, by, width, alpha in strokes:
            hw = width / 2
            pad = hw + s
            x0, x1 = max(0, int((min(ax, bx) - pad) / s)), min(n0 - 1, int((max(ax, bx) + pad) / s))
            y0, y1 = max(0, int((min(ay, by) - pad) / s)), min(n0 - 1, int((max(ay, by) + pad) / s))
            bx0, by0, bx1, by1 = min(bx0, x0), min(by0, y0), max(bx1, x1), max(by1, y1)
            vx, vy = bx - ax, by - ay
            ll = vx * vx + vy * vy
            for ty in range(y0, y1 + 1):
                cy = (ty + 0.5) * s
                for tx in range(x0, x1 + 1):
                    cx = (tx + 0.5) * s
                    t = ((cx - ax) * vx + (cy - ay) * vy) / ll if ll > 0 else 0.0
                    t = 0.0 if t < 0 else 1.0 if t > 1 else t
                    qx, qy = ax + vx * t - cx, ay + vy * t - cy
                    d = math.sqrt(qx * qx + qy * qy)
                    cov = (min(d + hw, s / 2) - max(d - hw, -s / 2)) / s
                    if cov > 0:
                        k = ty * n0 + tx
                        c0[k] += (1 - c0[k]) * alpha * min(1.0, cov)
        if bx1 < 0:
            return None
        f = CRACK_N0 // CRACK_N1
        for ty in range(by0 // f, by1 // f + 1):
            for tx in range(bx0 // f, bx1 // f + 1):
                acc = 0.0
                for yy in range(ty * f, ty * f + f):
                    base = yy * n0 + tx * f
                    for xx in range(f):
                        acc += c0[base + xx]
                self.c1[ty * CRACK_N1 + tx] = acc / (f * f)
        w = ZONE / CRACK_N0
        return (bx0 * w - ZONE / 2 - 0.3, by0 * w - ZONE / 2 - 0.3, (bx1 + 1) * w - ZONE / 2 + 0.3, (by1 + 1) * w - ZONE / 2 + 0.3)

    def at(self, x, z, far):
        """Slush at world (x, z), bilinear: the crack canvas maps (x / 16 + 0.5, z / 16 + 0.5) to its pixels."""
        if far:
            n, img = CRACK_N1, self.c1
        else:
            n, img = CRACK_N0, self.c0
        fx = (x / ZONE + 0.5) * n - 0.5
        fy = (z / ZONE + 0.5) * n - 0.5
        if fx < 0 or fy < 0 or fx >= n - 1 or fy >= n - 1:
            return 0.0
        x0, y0 = int(fx), int(fy)
        wx, wy = fx - x0, fy - y0
        k = y0 * n + x0
        return (img[k] * (1 - wx) + img[k + 1] * wx) * (1 - wy) + (img[k + n] * (1 - wx) + img[k + n + 1] * wx) * wy


def lut(v):
    k = int(v * LUT_SCALE)
    return LUT[0 if k < 0 else LUT_MAX if k > LUT_MAX else k]


def spans(pts, PW, PH):
    """Scanline fill of a polygon in pixel coordinates: (row, first, end) for every run of pixel centres inside."""
    ys = [p[1] for p in pts]
    y0 = max(0, math.ceil(min(ys) - 0.5))
    y1 = min(PH - 1, math.floor(max(ys) - 0.5))
    n = len(pts)
    out = []
    for py in range(y0, y1 + 1):
        yc = py + 0.5
        xs = []
        ax, ay = pts[-1]
        for k in range(n):
            bx, by = pts[k]
            if (ay > yc) != (by > yc):
                xs.append(ax + (yc - ay) * (bx - ax) / (by - ay))
            ax, ay = bx, by
        xs.sort()
        for j in range(0, len(xs) - 1, 2):
            xa = max(0, math.ceil(xs[j] - 0.5))
            xb = min(PW, math.ceil(xs[j + 1] - 0.5))
            if xa < xb:
                out.append((py, xa, xb))
    return out


def rot(q):
    """The rotation matrix of a unit quaternion (Matrix4.compose's 3 x 3 part)."""
    x, y, z, w = q.x, q.y, q.z, q.w
    return ((1 - 2 * (y * y + z * z), 2 * (x * y - w * z), 2 * (x * z + w * y)),
            (2 * (x * y + w * z), 1 - 2 * (x * x + z * z), 2 * (y * z - w * x)),
            (2 * (x * z - w * y), 2 * (y * z + w * x), 1 - 2 * (x * x + y * y)))


class Renderer:
    """Draws the page's scene from the orbit camera: surroundings, the snow sheet with its mask and cracks, open
    water (three.js's Water shader), the hole walls, and the floating pieces (top and cut sides), depth-tested."""

    def __init__(self, look):
        self.look = look
        self.layer = self.view = self.cam = None
        self.cam_key = None
        self.cracks = CrackRaster()
        self.strokes_seen = (None, 0)
        self.hole_key = None
        self.edge_key = None
        self.edge_rows = None
        self.water_px = []
        self.L_UP = look.light((0.0, 1.0, 0.0))
        self.A_UP = look.ambient((0.0, 1.0, 0.0))

    # ---- the sheet: snow, slush in the cracks, the fade at the rim, blended over the surroundings ----
    def _sheet_pixel(self, i, xs, zs, alpha, far):
        lay, look = self.layer, self.look
        al = lay.alb[i]
        s = self.cracks.at(xs, zs, far)
        L, A = self.L_UP, self.A_UP
        if s > 0.002:
            F = schlick(0.04, -lay.DY[i])
            rf = lay.reflection(look, i)
            # roughness mix(1, 0.22, slush): the wet snow mirrors a little of the sky
            rr = [al[c] * (1 - s + s * SLUSH_TINT[c]) * L[c] + s * F * rf[c] + (1 - s) * 0.04 * A[c] for c in range(3)]
        else:
            rr = [al[c] * L[c] + 0.04 * A[c] for c in range(3)]
        col = [lut(rr[0]), lut(rr[1]), lut(rr[2])]
        if alpha < 1:
            bg = lay.BG[i]
            col = [col[c] * alpha + bg[c] * (1 - alpha) for c in range(3)]
        return col

    def _rebuild(self, page, view, cam):
        self.layer = lay = Layer(self.look, view, cam)
        n = view.PW * view.PH
        self.R, self.G, self.B, self.Z = [0.0] * n, [0.0] * n, [0.0] * n, [INF] * n
        for i in range(n):
            bg = lay.BG[i]
            if bg is not None:
                self.R[i], self.G[i], self.B[i] = bg
        self._sync_cracks(page, everything=True)

    def _sync_cracks(self, page, everything=False):
        """Paint the strokes drawSeg has added since the last frame; recolour the sheet pixels they touched."""
        lst, seen = self.strokes_seen
        if lst is not page.strokes:                  # a new page, or clearIce() after Freeze it again
            if lst is not None:
                self.cracks = CrackRaster()
                everything = True
            seen = 0
        box = self.cracks.paint(page.strokes[seen:])
        self.strokes_seen = (page.strokes, len(page.strokes))
        if not everything and box is None:
            return
        x0, z0, x1, z1 = (-INF, -INF, INF, INF) if everything else box
        R, G, B, Z = self.R, self.G, self.B, self.Z
        alb, at = self.layer.alb, self.cracks.at
        (L0, L1, L2), (A0, A1, A2) = self.L_UP, self.A_UP
        a0, a1, a2 = 0.04 * A0, 0.04 * A1, 0.04 * A2
        for i, xs, zs, ts, alpha, far in self.layer.sheet:
            if x0 <= xs <= x1 and z0 <= zs <= z1:
                Z[i] = ts
                if alpha == 1 and at(xs, zs, far) <= 0.002:    # plain snow, the common case: _sheet_pixel inlined
                    c = alb[i]
                    R[i], G[i], B[i] = lut(c[0] * L0 + a0), lut(c[1] * L1 + a1), lut(c[2] * L2 + a2)
                else:
                    R[i], G[i], B[i] = self._sheet_pixel(i, xs, zs, alpha, far)
        self.hole_key = None                         # hole pixels may have been painted over: redo them

    def _sync_holes(self, page):
        """Which sheet pixels are cut out (the mask): those over water, and those that look through the cut at the
        hole's wall (the ray passes the hole at y = 0 but meets the water level under unbroken ice)."""
        key = (page.hole_version, id(page.holes), len(page.holes))
        if key == self.hole_key:
            return
        self.hole_key = key
        lay, look = self.layer, self.look
        grid = {}
        for h in page.holes:
            x0, z0, x1, z1 = poly_box(h)
            for gx in range(math.floor(x0 / HOLE_CELL), math.floor(x1 / HOLE_CELL) + 1):
                for gz in range(math.floor(z0 / HOLE_CELL), math.floor(z1 / HOLE_CELL) + 1):
                    grid.setdefault((gx, gz), []).append(h)

        def in_hole(x, z):
            for h in grid.get((math.floor(x / HOLE_CELL), math.floor(z / HOLE_CELL)), ()):
                if in_poly(x, z, h):
                    return True
            return False
        self.water_px = []
        R, G, B, Z = self.R, self.G, self.B, self.Z
        top = self.edge_rows[-1] if self.edge_rows else hex_linear(EDGE_SNOW)
        reach = (PIECE_R + 0.2) ** 2
        for i, xs, zs, ts, alpha, far in lay.sheet:
            if xs * xs + zs * zs > reach:
                continue
            if not (grid and in_hole(xs, zs)):
                if Z[i] != ts:                       # a hole pixel before Freeze it again: snow once more
                    R[i], G[i], B[i] = self._sheet_pixel(i, xs, zs, alpha, far)
                    Z[i] = ts
                continue
            w = lay.water.get(i)
            if w and in_hole(w[0], w[1]):
                self.water_px.append((i, w[0], w[1], w[2]))
                Z[i] = w[2]
            else:
                # The wall: the edge canvas's top rows (snow), facing the camera, glossy (lines 522-524, 584-606).
                dx, dy, dz = lay.DX[i], lay.DY[i], lay.DZ[i]
                hn = math.sqrt(dx * dx + dz * dz) or 1.0
                nx, nz = -dx / hn, -dz / hn
                Lw = look.light((nx, 0.0, nz))
                dn = dx * nx + dz * nz
                F = schlick(0.04, min(1.0, -dn)) * (1 + EDGE_COAT)
                sky = look.sky_lin(dx - 2 * dn * nx, abs(dy), dz - 2 * dn * nz)
                R[i], G[i], B[i] = (lut(top[c] * Lw[c] + F * sky[c]) for c in range(3))
                Z[i] = (ts + (w[2] if w else ts)) / 2

    def _water(self, page, R, G, B):
        """three.js's Water fragment shader (examples/jsm/objects/Water.js, r170) for each open-water pixel: four
        scrolling samples of the normal map, the sun's glint and diffuse light, the mirror image displaced by the
        normal, Schlick reflectance with rf0 0.3, then ACES. No shadow map: getShadowMask() is taken as 1."""
        if not self.water_px:
            return
        look, lay, view = self.look, self.layer, self.view
        t = page.water_time
        ds = page.distortion
        PW = view.PW
        PH = view.PH
        n_px = PW * PH
        # The normal map repeats every 103 m, so the noise is smooth at a pixel's size: sample it on a 0.4 m grid.
        gx0 = math.floor(min(w[1] for w in self.water_px) / 0.4) - 1
        gz0 = math.floor(min(w[2] for w in self.water_px) / 0.4) - 1
        gw = math.floor(max(w[1] for w in self.water_px) / 0.4) - gx0 + 2
        gh = math.floor(max(w[2] for w in self.water_px) / 0.4) - gz0 + 2
        grid = []
        o2x, o2z, o3x, o3z = t / 101.0, t / 97.0, t / 109.0, t / -113.0
        for gz in range(gh):
            z = (gz0 + gz) * 0.4
            for gx in range(gw):
                x = (gx0 + gx) * 0.4
                a = look.waves_at(x / 103.0 + t / 17.0, z / 103.0 + t / 29.0)
                b = look.waves_at(x / 107.0 - t / -19.0, z / 107.0 - t / 31.0)
                c = look.waves_at(x / 8907.0 + o2x, z / 9803.0 + o2z)
                d = look.waves_at(x / 1091.0 - o3x, z / 1027.0 - o3z)
                nx = (a[0] + b[0] + c[0] + d[0]) * 0.5 - 1.0
                ny = (a[1] + b[1] + c[1] + d[1]) * 0.5 - 1.0
                nz = (a[2] + b[2] + c[2] + d[2]) * 0.5 - 1.0
                sx, sy, sz = nx * 1.5, nz, ny * 1.5          # normalize(noise.xzy * vec3(1.5, 1.0, 1.5))
                ln = math.sqrt(sx * sx + sy * sy + sz * sz)
                grid.append((sx / ln, sy / ln, sz / ln))
        S0, S1, S2 = SUN
        DX, DY, DZ = lay.DX, lay.DY, lay.DZ
        W0, W1, W2 = WSUN_LIN
        C0, C1, C2 = WATER_LIN
        for i, xw, zw, tw in self.water_px:
            fx, fz = xw / 0.4 - gx0, zw / 0.4 - gz0
            ix, iz = int(fx), int(fz)
            wx, wz = fx - ix, fz - iz
            k = iz * gw + ix
            p, q, r_, s_ = grid[k], grid[k + 1], grid[k + gw], grid[k + gw + 1]
            nx = (p[0] * (1 - wx) + q[0] * wx) * (1 - wz) + (r_[0] * (1 - wx) + s_[0] * wx) * wz
            ny = (p[1] * (1 - wx) + q[1] * wx) * (1 - wz) + (r_[1] * (1 - wx) + s_[1] * wx) * wz
            nz = (p[2] * (1 - wx) + q[2] * wx) * (1 - wz) + (r_[2] * (1 - wx) + s_[2] * wx) * wz
            ln = math.sqrt(nx * nx + ny * ny + nz * nz)
            nx, ny, nz = nx / ln, ny / ln, nz / ln
            ex, ey, ez = -DX[i], -DY[i], -DZ[i]                  # eyeDirection
            ns = nx * S0 + ny * S1 + nz * S2
            rx, ry, rz = -S0 + 2 * ns * nx, -S1 + 2 * ns * ny, -S2 + 2 * ns * nz   # reflect(-sunDirection, n)
            dirn = ex * rx + ey * ry + ez * rz
            spec = dirn ** 100 * 2.0 if dirn > 0 else 0.0       # pow(direction, shiny 100) * spec 2
            diff = (ns if ns > 0 else 0.0) * 0.5                # max(dot(sunDirection, n), 0) * diffuse 0.5
            k = (0.001 + 1.0 / tw) * ds                         # distortion = n.xz * (0.001 + 1 / distance) * scale
            j = i + int(nx * k * PW) - int(nz * k * PH) * PW
            if j < 0 or j >= n_px:
                j = i
            rf = lay.reflection(look, j)
            theta = ex * nx + ey * ny + ez * nz
            theta = theta if theta > 0 else 0.0
            m = 1.0 - theta
            refl = 0.3 + 0.7 * (m * m * m * m * m)
            keep = 1 - refl
            R[i] = lut((W0 * W0 * diff * 0.3 + theta * C0) * keep + (0.1 + rf[0] * 0.9 + rf[0] * W0 * spec) * refl)
            G[i] = lut((W1 * W1 * diff * 0.3 + theta * C1) * keep + (0.1 + rf[1] * 0.9 + rf[1] * W1 * spec) * refl)
            B[i] = lut((W2 * W2 * diff * 0.3 + theta * C2) * keep + (0.1 + rf[2] * 0.9 + rf[2] * W2 * spec) * refl)

    def _pieces(self, page, R, G, B, Z):
        look, lay, view, cam = self.look, self.layer, self.view, self.cam
        PW, PH = view.PW, view.PH
        ex, ey, ez = cam.p
        f, r, u = cam.f, cam.r, cam.u
        sx, sy = cam.sx, cam.sy
        DX, DY, DZ = lay.DX, lay.DY, lay.DZ
        rows = self.edge_rows
        cracks = self.cracks
        pix = view.pix
        A = self.A_UP
        h = T / 2

        def project(p):
            vx, vy, vz = p[0] - ex, p[1] - ey, p[2] - ez
            depth = vx * f[0] + vy * f[1] + vz * f[2]
            if depth < NEAR:
                return None
            return (((vx * r[0] + vy * r[1] + vz * r[2]) / depth * sx + 1) * 0.5 * PW,
                    (1 - (vx * u[0] + vy * u[1] + vz * u[2]) / depth * sy) * 0.5 * PH)

        for b in page.pieces:
            (m00, m01, m02), (m10, m11, m12), (m20, m21, m22) = rot(b.quat)
            px_, py_, pz_ = b.pos.x, b.pos.y, b.pos.z
            top, bot = [], []
            for lx, lz in b.local:
                top.append((px_ + m00 * lx + m01 * h + m02 * lz, py_ + m10 * lx + m11 * h + m12 * lz, pz_ + m20 * lx + m21 * h + m22 * lz))
                bot.append((px_ + m00 * lx - m01 * h + m02 * lz, py_ + m10 * lx - m11 * h + m12 * lz, pz_ + m20 * lx - m21 * h + m22 * lz))
            ptop = [project(p) for p in top]
            if None in ptop:
                continue
            pbot = [project(p) for p in bot]
            # The cut sides (a level piece shows 1.3 cm of them above the water): edge canvas, clearcoat.
            nloc = len(b.local)
            wind = 1 if poly_area(b.local) > 0 else -1
            for k in range(nloc):
                k1 = (k + 1) % nloc
                if pbot[k] is None or pbot[k1] is None:
                    continue
                (ax_, az_), (bx_, bz_) = b.local[k], b.local[k1]
                ddx, ddz = bx_ - ax_, bz_ - az_
                lnl = math.sqrt(ddx * ddx + ddz * ddz) or 1.0
                lnx, lnz = ddz / lnl * wind, -ddx / lnl * wind   # outward, in the piece's own (x, z)
                n0, n1, n2 = m00 * lnx + m02 * lnz, m10 * lnx + m12 * lnz, m20 * lnx + m22 * lnz
                a0 = top[k]
                vx, vy, vz = a0[0] - ex, a0[1] - ey, a0[2] - ez
                num = -(n0 * vx + n1 * vy + n2 * vz)
                if num <= 0:
                    continue                                 # faces away: culled (FrontSide)
                quad = [ptop[k], ptop[k1], pbot[k1], pbot[k]]
                sp = spans(quad, PW, PH)
                if not sp:
                    continue
                Ls = look.light((n0, n1, n2))
                vl = math.sqrt(vx * vx + vy * vy + vz * vz)
                vx, vy, vz = vx / vl, vy / vl, vz / vl
                dn = vx * n0 + vy * n1 + vz * n2
                sky = look.sky_lin(vx - 2 * dn * n0, abs(vy - 2 * dn * n1), vz - 2 * dn * n2)
                F = schlick(0.04, min(1.0, -dn)) * (1 + EDGE_COAT)
                for py, xa, xb in sp:
                    for i in range(py * PW + xa, py * PW + xb):
                        dd = DX[i] * n0 + DY[i] * n1 + DZ[i] * n2
                        if dd >= 0:
                            continue
                        t = -num / dd
                        if t >= Z[i]:
                            continue
                        hx, hy, hz = ex + DX[i] * t - px_, ey + DY[i] * t - py_, ez + DZ[i] * t - pz_
                        row = int((hx * m01 + hy * m11 + hz * m21 + h) / T * 256)   # height in the piece's own frame
                        c = rows[0 if row < 0 else 255 if row > 255 else row]
                        Z[i] = t
                        R[i] = lut(c[0] * Ls[0] + F * sky[0])
                        G[i] = lut(c[1] * Ls[1] + F * sky[1])
                        B[i] = lut(c[2] * Ls[2] + F * sky[2])
            # The snowy top: Snow 02 and the crack canvas where the piece was cut from (its UVs are world x, -z).
            p0 = top[0]
            num = m01 * (ex - p0[0]) + m11 * (ey - p0[1]) + m21 * (ez - p0[2])
            if num <= 0:
                continue                                     # seen from below
            Lt = look.light((m01, m11, m21))
            L0, L1, L2 = Lt
            for py, xa, xb in spans(ptop, PW, PH):
                for i in range(py * PW + xa, py * PW + xb):
                    dd = DX[i] * m01 + DY[i] * m11 + DZ[i] * m21
                    if dd >= 0:
                        continue
                    t = -num / dd
                    if t >= Z[i]:
                        continue
                    hx, hy, hz = ex + DX[i] * t - px_, ey + DY[i] * t - py_, ez + DZ[i] * t - pz_
                    lx = hx * m00 + hy * m10 + hz * m20 + b.cx
                    lz = hx * m02 + hy * m12 + hz * m22 + b.cz
                    far = t * pix / -dd > 0.06
                    a0, a1, a2 = look.snow(lx, lz, far)
                    s = cracks.at(lx, lz, far)
                    Z[i] = t
                    if s > 0.002:
                        a0 *= 1 - s + s * SLUSH_TINT[0]
                        a1 *= 1 - s + s * SLUSH_TINT[1]
                        a2 *= 1 - s + s * SLUSH_TINT[2]
                    R[i] = lut(a0 * L0 + 0.04 * A[0])
                    G[i] = lut(a1 * L1 + 0.04 * A[1])
                    B[i] = lut(a2 * L2 + 0.04 * A[2])

    def render(self, page, view, cam_pos):
        key = (view.cols, view.rows, view.half, cam_pos)
        if key != self.cam_key:
            self.view, self.cam, self.cam_key = view, Cam(cam_pos, view), key
            self._rebuild(page, view, self.cam)
        ek = (page.snow_rows, id(page.bubbles))
        if ek != self.edge_key:
            self.edge_key = ek
            self.edge_rows = edge_profile(page.snow_rows, page.bubbles)
            self.hole_key = None
        self._sync_cracks(page)
        self._sync_holes(page)
        R, G, B, Z = self.R[:], self.G[:], self.B[:], self.Z[:]
        self._water(page, R, G, B)
        self._pieces(page, R, G, B, Z)
        return R, G, B


def pick(page, view, cam_pos, col, row):
    """The page's raycast for a click on picture cell (col, row): the nearest front face of any piece (three.js tests
    them all, whatever lies in front), else where the ray meets the ice plane y = 0 (None if it never does)."""
    cam = Cam(cam_pos, view)
    ax = ((col + 0.5) / view.cols * 2 - 1) * view.tv * view.aspect
    ay = (1 - (row + 0.5) / view.rows * 2) * view.tv
    dx, dy, dz = cam.ray(ax, ay)
    ex, ey, ez = cam.p
    best, hit = INF, None
    for b in page.pieces:
        m = rot(b.quat)

        def local(px, py, pz):
            vx, vy, vz = px - b.pos.x, py - b.pos.y, pz - b.pos.z
            return (vx * m[0][0] + vy * m[1][0] + vz * m[2][0], vx * m[0][1] + vy * m[1][1] + vz * m[2][1],
                    vx * m[0][2] + vy * m[1][2] + vz * m[2][2])
        # In the piece's own frame the ray is o + d t and the piece the prism of `local` from y = -T/2 to T/2.
        o = local(ex, ey, ez)
        d1 = local(ex + dx, ey + dy, ez + dz)
        d = (d1[0] - o[0], d1[1] - o[1], d1[2] - o[2])
        if d[1] < 0 and o[1] > T / 2:                       # the top, from above
            t = (T / 2 - o[1]) / d[1]
            if t < best and in_poly(o[0] + d[0] * t, o[2] + d[2] * t, b.local):
                best, hit = t, b
        nloc = len(b.local)
        wind = 1 if poly_area(b.local) > 0 else -1
        for k in range(nloc):
            (ax_, az_), (bx_, bz_) = b.local[k], b.local[(k + 1) % nloc]
            ddx, ddz = bx_ - ax_, bz_ - az_
            nx, nz = ddz * wind, -ddx * wind
            den = d[0] * nx + d[2] * nz
            if den >= 0:
                continue                                    # back face: culled, as for FrontSide materials
            t = ((ax_ - o[0]) * nx + (az_ - o[2]) * nz) / den
            if not 0 < t < best:
                continue
            if not -T / 2 <= o[1] + d[1] * t <= T / 2:
                continue
            s = ((o[0] + d[0] * t - ax_) * ddx + (o[2] + d[2] * t - az_) * ddz) / (ddx * ddx + ddz * ddz)
            if 0 <= s <= 1:
                best, hit = t, b
    if hit is not None:
        return (hit, V3(ex + dx * best, ey + dy * best, ez + dz * best)), None
    if dy == 0:
        return None, None
    t = -ey / dy
    if t < 0:
        return None, None
    return None, V3(ex + dx * t, 0.0, ez + dz * t)


# ---------- terminal output ----------
RAMP = " .,:-~=+*vxo%#&W@"
HUD_BG, HUD_FG = (240, 245, 249), (22, 32, 42)    # the page's --card and --ink (lines 14, 16)
STATUS_ROWS = 2
MIN_W, MIN_H = 40, 16
FPS_CAP = 30
MOUSE_ON, MOUSE_OFF = "\x1b[?1002h\x1b[?1006h", "\x1b[?1002l\x1b[?1006l"   # SGR reports: presses, drags, releases
MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
ESC_PREFIX_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*|O)?")     # a sequence cut off mid-way (or a lone Esc so far)
CSI_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*[@-~]|O.)")        # any complete CSI or SS3 key sequence
ARROWS = {"A": "up", "B": "down", "C": "right", "D": "left"}
ESC_WAIT = 0.25                    # how long a cut-off sequence may wait for its end before it is dropped


def to_ansi(frame, view, lines):
    R, G, B = frame
    PW = view.PW
    r8 = [int(v + 0.5) for v in R]
    g8 = [int(v + 0.5) for v in G]
    b8 = [int(v + 0.5) for v in B]
    out = ["\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dm" % (HUD_BG + HUD_FG)]
    for s in lines:
        out.append(s + "\r\n")
    half = view.half
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        last = None
        for x in range(view.cols):
            sx = x >> 1 if half else x
            cell = (r8[a + sx], g8[a + sx], b8[a + sx], r8[b + sx], g8[b + sx], b8[b + sx])
            if cell == last:
                out.append("\u2580")
            else:
                out.append("\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm\u2580" % cell)
                last = cell
        if k < view.rows - 1:
            out.append("\r\n")
    return "".join(out)


def to_text(frame, view):
    R, G, B = frame
    PW, n = view.PW, len(RAMP) - 1
    rows = []
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        s = []
        for x in range(view.cols):
            sx = x >> 1 if view.half else x
            m = (max(R[a + sx], G[a + sx], B[a + sx]) + max(R[b + sx], G[b + sx], B[b + sx])) / 510
            s.append(RAMP[min(n, max(0, int(m * n + 0.5)))])
        rows.append("".join(s).rstrip())
    return rows


def status_lines(page, clock, W, paused, fps, half):
    if page.growing:
        state = "cracking"
    elif page.holes:
        state = "broken"
    else:
        state = "tap the ice" if not page.hint_gone else "frozen"
    parts = ["ice break", state, "%d pieces, %d holes" % (len(page.pieces), len(page.holes)),
             "hole size %.2f" % page.settings["force"], "water %s" % ("breeze" if page.water_speed > 0.2 else "calm")]
    extra = "t %.1fs%s%s%s · click/Enter crack · \u2190\u2191\u2192\u2193 look · +/- zoom · [ ] size · W water · R freeze · Space · Q" % (
        clock, " · %.0f fps" % fps if fps else "", " · half width" if half else "", " · paused" if paused else "")
    full = " · ".join(parts)
    if len(full) <= W:
        lines = [full, extra]
    else:
        lines = [" · ".join(parts[:3]), " · ".join(parts[3:]) + " · " + extra]
    return [(" " + x)[:W].ljust(W) for x in lines]


_pending = ""        # an unfinished escape sequence carried over to the next read
_pending_at = 0.0    # when it arrived


def read_keys(fd):
    """Keys pressed since the last frame: names ("up", "enter", "esc", letters), plus ("mouse", b, x, y, down).
    A sequence split across reads (F5 sent in two writes) waits up to ESC_WAIT for its end; Home, End, F-keys and
    Shift+arrows are complete sequences and are dropped, never read as Esc."""
    global _pending, _pending_at
    fresh = ""
    while select.select([fd], [], [], 0)[0]:
        chunk = os.read(fd, 256)
        if not chunk:
            break
        fresh += chunk.decode(errors="ignore")
    now = time.monotonic()
    carried = _pending
    data, _pending = carried + fresh, ""
    keys, i = [], 0
    while i < len(data):
        if data[i] == "\x1b":
            if data[i + 1:i + 2] in ("[", "O") and data[i + 2:i + 3] in ARROWS:
                keys.append(ARROWS[data[i + 2]])         # plain arrows; Shift/Ctrl+arrows carry a ;2 and fall to CSI_RE
                i += 3
                continue
            m = MOUSE_RE.match(data, i)
            if m:
                keys.append(("mouse", int(m[1]), int(m[2]), int(m[3]), m[4] == "M"))
                i = m.end()
                continue
            if ESC_PREFIX_RE.fullmatch(data, i):         # cut off mid-way, or a lone Esc that may start a sequence
                since = _pending_at if carried and i == 0 else now
                if now - since < ESC_WAIT:
                    _pending, _pending_at = data[i:], since
                    break
                if data[i + 1:i + 2] in ("[", "O"):      # its end never came: drop it, it was not an Esc press
                    break
            m = CSI_RE.match(data, i)
            if m:
                i = m.end()
                continue
            if data.startswith("\x1b[<", i):             # a malformed mouse report
                i += 3
                continue
            keys.append("esc")
        elif data[i] in "\r\n":
            keys.append("enter")
        else:
            keys.append(data[i].lower() if data[i].isalpha() else data[i])
        i += 1
    return keys


FORCE_RANGE, FORCE_STEP = (0.5, 1.6), 0.05            # line 110: the Hole size slider


def slider_value(value, step):
    """One step of the Hole size slider, kept on its 0.05 grid and in range, as the string input.value gives."""
    k = round(value / FORCE_STEP) + step
    v = min(FORCE_RANGE[1], max(FORCE_RANGE[0], k / round(1 / FORCE_STEP)))
    return ("%.2f" % v).rstrip("0").rstrip(".")


# ---------- checks: the twin dumps ----------
# --dump-crack: iceCrack, polyArea and slabFrom for 6 seeds at three tap points, hole radii 0.5..1.5 m (as the page's
# ice-check.mjs: seed * 4271, 0.5 + (seed % 5) * 0.25).
CRACK_TAPS = [(0, 0), (1, -2), (-2.7, 1.9)]


def dump_crack():
    out = []
    for seed in range(1, 7):
        for px, pz in CRACK_TAPS:
            hole_r = 0.5 + (seed % 5) * 0.25
            c = ice_crack(px, pz, hole_r, lehmer(seed * 4271))
            slabs = [slab_from(p) for p in c["cells"]]
            out.append(json.dumps({"case": [seed, px, pz, hole_r], "cells": c["cells"], "lines": c["lines"],
                                   "outline": c["outline"], "areas": [poly_area(p) for p in c["cells"]],
                                   "slabs": [[s["cx"], s["cz"], s["area"], s["mass"], s["inertia"]] for s in slabs]}))
    return out


# --dump-session: scripted runs of the whole page, one seed each, frame(now) every `step` ms. Events happen before
# that frame: "enter" (the Enter key), "tap_ice x z" (a tap whose ray meets the ice at x, z and no piece),
# "tap_hole k" (a tap at the centroid of holes[k]), "tap_piece k" (the ray hits pieces[k] at the middle of its top),
# "force v" (the Hole size slider), "water calm|breeze", "reset" (Freeze it again).
SESSIONS = [
    {"name": "calm, three cracks, every kind of tap", "seed": 7, "step": 1000 / 30, "frames": 330, "still": False,
     "events": [[1, "enter"], [80, "tap_hole", 0], [100, "tap_piece", 2], [130, "tap_ice", 2.2, -1.4], [200, "enter"],
                [240, "force", "1.6"], [241, "tap_ice", -2.5, 2.0], [300, "water", "breeze"]]},
    {"name": "small holes in a breeze, slow frames (dt capped at 1/20 s), reset", "seed": 11, "step": 70, "frames": 170,
     "still": False,
     "events": [[1, "force", "0.5"], [1, "water", "breeze"], [2, "tap_ice", 0.4, 0.3], [60, "reset"], [61, "enter"],
                [100, "tap_hole", 1], [130, "tap_ice", 4.0, 3.0]]},
    {"name": "reduced motion: cracks at once, still water", "seed": 3, "step": 1000 / 60, "frames": 90, "still": True,
     "events": [[1, "enter"], [30, "tap_ice", 1.5, 1.5], [50, "tap_piece", 0]]},
]


def piece_state(b):
    return [b.pos.x, b.pos.y, b.pos.z, b.quat.x, b.quat.y, b.quat.z, b.quat.w,
            b.vel.x, b.vel.y, b.vel.z, b.ang.x, b.ang.y, b.ang.z]


def run_event(pg, ev):
    kind = ev[1]
    if kind == "enter":
        pg.key_enter()
    elif kind == "tap_ice":
        pg.tap(None, V3(ev[2], 0, ev[3]))
    elif kind == "tap_hole":
        if ev[2] < len(pg.holes):
            s = slab_from(pg.holes[ev[2]])
            pg.tap(None, V3(s["cx"], 0, s["cz"]))
    elif kind == "tap_piece":
        if ev[2] < len(pg.pieces):
            b = pg.pieces[ev[2]]
            pg.tap((b, V3(0, T / 2, 0).apply_quaternion(b.quat).add(b.pos)), None)
    elif kind == "force":
        pg.set_force(ev[2])
    elif kind == "water":
        pg.set_water(ev[2])
    elif kind == "reset":
        pg.reset_lake()


def dump_session():
    out = []
    for run in SESSIONS:
        pg = Page(lehmer(run["seed"]), 0.0, run["still"])
        out.append(json.dumps({"session": run, "snowRows": pg.snow_rows, "bubbles": [list(r) for r in pg.bubbles]}))
        seen, kept = set(), []        # kept: a freed crack's id() could come back for the next one
        for f in range(1, run["frames"] + 1):
            for ev in run["events"]:
                if ev[0] == f:
                    run_event(pg, ev)
            new = [g for g in pg.growing if id(g) not in seen]
            for g in new:
                seen.add(id(g))
                kept.append(g)
            walls_before = len(pg.walls)
            pg.frame(f * run["step"])
            out.append(json.dumps({
                "f": f,
                "cracks": [[g.x, g.z, g.hole_r, g.cells, g.outline, [[s[0][0], s[0][1], s[1][0], s[1][1], s[2]] for s in g.segs]]
                           for g in new],
                "growing": [[g.drawn, 1 if g.broken else 0, g.t] for g in pg.growing],
                "holes": len(pg.holes), "walls": len(pg.walls),
                "newWalls": [[w["pos"], w["uv"]] for w in pg.walls[walls_before:]],
                "strokes": [s[:5] for s in pg.strokes], "masks": pg.mask_fills, "uploads": pg.uploads,
                "pieces": [piece_state(b) for b in pg.pieces],
                "water": [pg.water_time, pg.water_speed, pg.distortion, pg.settings["force"]]}))
            pg.strokes, pg.mask_fills, pg.uploads = [], [], []
    return out


def write_safely(text):
    try:
        sys.stdout.write(text)
        sys.stdout.flush()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())



def scene_size():
    W, H = shutil.get_terminal_size((100, 40))
    return W, H - STATUS_ROWS


def make_page(rand, args):
    page = Page(rand, 0.0, args.reduced_motion)
    page.set_force(args.force)
    page.set_water(args.water)
    return page


def snapshot(page, at):
    """The --at path: Enter at t = 0, the page's frame() every 1/30 s up to T (performance.now() in ms)."""
    page.key_enter()
    frames = js_round(at * 30)
    orbit = Orbit()
    for f in range(1, frames + 1):
        page.frame(f * (1000 / 30))
        orbit.update()
    return frames / 30, orbit


# ---------- checks ----------
def square_body(side, y, tilt_deg):
    """The page's ice-check.mjs test piece: a square slab, tilted about x."""
    s = side / 2
    slab = slab_from([[-s, -s], [s, -s], [s, s], [-s, s]])
    return Body(slab, None, V3(0, y, 0), Q4().set_from_axis_angle(V3(1, 0, 0), math.radians(tilt_deg)), V3(), V3())


def selftest():
    ok = True

    def report(name, passed, detail):
        nonlocal ok
        ok = ok and passed
        print("%s  %s: %s" % ("PASS" if passed else "FAIL", name, detail))

    # 1. The seeded rand is the minimal standard generator: 16807, 282475249, 1622650073 from seed 1.
    r = lehmer(1)
    got = [round(r() * 2147483647) for _ in range(3)]
    report("lehmer(1) = minstd", got == [16807, 282475249, 1622650073], "%s" % got)

    # 2. The pinned math: known answers, and within an ulp or two of CPython's libm over a sweep.
    known = [(js_hypot(3, 4), 5.0), (js_sin(0.5), 0.479425538604203), (js_cos(0.5), 0.8775825618903728),
             (js_sin(math.pi / 6 * 7), -0.4999999999999997), (js_hypot(1e-200, 1e-200), 1.4142135623730951e-200)]
    bad = [(a, b) for a, b in known if a != b]
    worst = 0.0
    rr = lehmer(5)
    for _ in range(20000):
        x, y = (rr() - 0.5) * 20, (rr() - 0.5) * 20
        for a, b in ((js_sin(x), math.sin(x)), (js_cos(x), math.cos(x)), (js_hypot(x, y), math.hypot(x, y))):
            worst = max(worst, abs(a - b) / max(abs(b), 1e-300))
    report("pinned math", not bad and worst < 4.5e-16, "%d known answers off, worst relative gap to libm %.2e over 60000 calls"
           % (len(bad), worst))

    # 3. The edge canvas takes the page's first 1500 Math.random calls, and snowRows = round(1.5 / 13.5 x 256) = 28.
    r1, r2 = lehmer(9), lehmer(9)
    pg = Page(r1)
    for _ in range(1500):
        r2()
    report("edge canvas draws", pg.snow_rows == 28 and len(pg.bubbles) == 300 and r1() == r2(),
           "snowRows %d, %d bubbles, the next draw is the page's 1501st" % (pg.snow_rows, len(pg.bubbles)))

    # 4 and 5. ice-check.mjs 1 and 2: a flat 0.6 m square let go 2 mm high settles 114.54 / 1000 = 11.454 cm deep, its
    #    top level with the unbroken ice, and bobs at the natural period 2 pi / sqrt(rho_w g / areal) = 0.6795 s.
    p = square_body(0.6, -T / 2 + 0.002, 0)
    dt, ups, prev = 1 / 240, [], p.pos.y + T / 2
    for s in range(240 * 15):
        step_piece(p, dt)
        now = p.pos.y + T / 2
        if prev < 0 <= now and s < 240 * 4:
            ups.append(s * dt)
        prev = now
    top = p.pos.y + T / 2
    draft = WATER_Y - (p.pos.y - T / 2)
    report("floats level", abs(top) < 0.0005 and abs(draft - AREAL / RHO_WATER) < 0.0005,
           "top at %.3f mm, %.3f cm under water (expected %.3f)" % (top * 1000, draft * 100, AREAL / RHO_WATER * 100))
    expected = 2 * math.pi / math.sqrt(RHO_WATER * G / AREAL)
    period = (ups[-1] - ups[0]) / (len(ups) - 1) if len(ups) >= 3 else math.nan
    report("bob period", abs(period - expected) / expected < 0.03,
           "%.4f s over %d cycles (expected %.4f)" % (period, max(0, len(ups) - 1), expected))

    # 6. ice-check.mjs 3: let go tilted 20 degrees, it rights itself and comes to rest flat.
    p = square_body(0.6, -T / 2, 20)
    for _ in range(240 * 15):
        step_piece(p, 1 / 240)
    ny = V3(0, 1, 0).apply_quaternion(p.quat).y
    report("rights itself", ny > 0.9995 and p.ang.length() < 0.01 and p.vel.length() < 0.001,
           "from 20 deg to normal y %.6f, |w| %.1e, |v| %.1e" % (ny, p.ang.length(), p.vel.length()))

    # 7. push(): a push at the centre only sinks the piece; 0.2 m off-centre it also spins it by r x J / I.
    p = square_body(0.6, -T / 2, 0)
    push(p, p.pos.clone(), 0.5)
    q = square_body(0.6, -T / 2, 0)
    push(q, q.pos.clone().add(V3(0.2, 0, 0)), 0.5)
    want_w = -0.2 * 0.5 * q.mass / q.inertia
    report("push", abs(p.vel.y + 0.5) < 1e-15 and p.ang.length() == 0 and abs(q.ang.z - want_w) < 1e-12 and q.ang.x == 0,
           "centre: v %.6f m/s, w %g; 0.2 m off: w_z %.6f rad/s (r x J / I = %.6f)" % (p.vel.y, p.ang.length(), q.ang.z, want_w))

    # 8. ice-check.mjs 4: the pieces of 300 cracks tile their holes exactly, and none crosses itself.
    def cross(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    worst, problems, cells_n = 0.0, 0, 0
    for seed in range(1, 301):
        c = ice_crack(1, -2, 0.5 + (seed % 5) * 0.25, lehmer(seed * 4271))
        tot = 0.0
        for poly in c["cells"]:
            tot += abs(poly_area(poly))
            n = len(poly)
            cells_n += 1
            for e1 in range(n):
                for e2 in range(e1 + 2, n):
                    if e1 == 0 and e2 == n - 1:
                        continue
                    P, Q, U, W_ = poly[e1], poly[(e1 + 1) % n], poly[e2], poly[(e2 + 1) % n]
                    if cross(P, Q, U) * cross(P, Q, W_) < -1e-12 and cross(U, W_, P) * cross(U, W_, Q) < -1e-12:
                        problems += 1
        hole = abs(poly_area(c["outline"]))
        worst = max(worst, abs(tot - hole) / hole)
    report("cracks tile the hole", worst < 1e-9 and problems == 0,
           "300 holes, %d pieces, worst |sum of areas - hole| / hole = %.1e, %d self-crossings" % (cells_n, worst, problems))

    # 9. hole-check.mjs 1: the overlap test on shapes worked out by hand, crossed bars included.
    def sq(x, z, s):
        return [[x - s, z - s], [x + s, z - s], [x + s, z + s], [x - s, z + s]]
    cases = [(sq(0, 0, 1), sq(5, 5, 1), False), (sq(0, 0, 1), sq(1.5, 0, 1), True), (sq(0, 0, 1), sq(0, 0, 0.3), True),
             (sq(0, 0, 0.3), sq(0, 0, 1), True), (sq(0, 0, 1), sq(2.0001, 0, 1), False),
             ([[-2, -0.3], [2, -0.3], [2, 0.3], [-2, 0.3]], [[-0.3, -2], [0.3, -2], [0.3, 2], [-0.3, 2]], True)]
    wrong = sum(polys_overlap(a, b) != want for a, b, want in cases)
    report("overlap test", wrong == 0, "%d of %d hand-worked shapes wrong" % (wrong, len(cases)))

    # 10. breakOut through the page's own tap and frame(): every cell inside PIECE_R becomes a hole and its mask is
    #     cut, every hole over 0.004 m^2 floats a piece, and a second crack beside the first opens no ice that is
    #     already water (sampled 16 x 16 per cell, as hole-check.mjs 2).
    taps = accepted = over = 0
    mismatch = []
    for seed in range(1, 21):
        pg = Page(lehmer(seed * 7919))
        pg.tap(None, V3(0.0, 0.0, 0.0))
        g = pg.growing[0]
        f = 0
        while pg.growing:
            f += 1
            pg.frame(f * 1000 / 30)
        inside = [c for c in g.cells if not any(js_hypot(x, z) > PIECE_R for x, z in c)]
        floats = [c for c in inside if slab_from(c)["area"] >= 0.004]
        if len(pg.holes) != len(inside) or len(pg.pieces) != len(floats) or len(pg.mask_fills) != len(inside) or len(pg.walls) != 1:
            mismatch.append(seed)
        first = pg.holes[:]
        ang = seed * 2.399
        tx, tz = math.cos(ang) * g.hole_r * 1.15, math.sin(ang) * g.hole_r * 1.15
        if any(in_poly(tx, tz, h) for h in first):
            continue
        taps += 1
        pg.tap(None, V3(tx, 0.0, tz))
        while pg.growing:
            f += 1
            pg.frame(f * 1000 / 30)
        for cell in pg.holes[len(first):]:
            accepted += 1
            x0, z0, x1, z1 = poly_box(cell)
            for i in range(16):
                x = x0 + (i + 0.5) / 16 * (x1 - x0)
                for j in range(16):
                    z = z0 + (j + 0.5) / 16 * (z1 - z0)
                    if in_poly(x, z, cell) and any(in_poly(x, z, h) for h in first):
                        over += 1
    report("break out", not mismatch and taps >= 10 and accepted > 50 and over == 0,
           "20 cracks: holes, pieces, mask cuts and walls as the cells say%s; %d second cracks beside them opened %d cells, "
           "%d sample points over old water" % ("" if not mismatch else " except seeds %s" % mismatch, taps, accepted, over))

    # 11. The reveal: cracks run out at CRACK_SPEED = 6 m/s, and the middle breaks free on the first frame the reach
    #     passes 1.3 x holeR (or every segment is drawn). Worked out from the segments, then run through frame().
    bad_t = 0
    for seed in range(1, 11):
        pg = Page(lehmer(seed))
        pg.key_enter()
        g = pg.growing[0]
        expect = next(f for f in range(1, 10 ** 4) if f / 30 * 6 > g.hole_r * 1.3 or all(s[2] <= f / 30 * 6 for s in g.segs))
        f = 0
        while not g.broken:
            f += 1
            pg.frame(f * 1000 / 30)
            if any(s[2] > g.t * CRACK_SPEED for s in g.segs[:g.drawn]):
                bad_t += 1
        bad_t += f != expect
    report("crack reveal", bad_t == 0, "10 cracks broke out on the frame worked out from 6 m/s and 1.3 x holeR, "
           "no segment drawn before its time (%d misses)" % bad_t)

    # 12. The camera: OrbitControls from (-2.2, 2.3, 5.6) gives that position back; a 0.5 rad turn is applied in full
    #     through the damping (0.05 per frame); the polar angle stops at 1.38.
    o = Orbit()
    p0 = o.pos
    th0 = o.theta
    o.rotate_left(0.5)
    for _ in range(400):
        o.update()
    turn = th0 - o.theta
    o.rotate_up(-10)
    for _ in range(400):
        o.update()
    report("orbit camera", max(abs(a - b) for a, b in zip(p0, CAM_START)) < 1e-12 and abs(turn - 0.5) < 2e-5 and o.phi == MAX_POLAR,
           "start %s, turned %.6f of 0.5 rad, polar stops at %.2f" % (tuple(round(v, 12) for v in p0), turn, o.phi))

    # 13. The picture at 120 x 38 cells: a click on a cell meets the ice where that cell looks; the intact sheet is
    #     snow and the surroundings are the photo untouched; after a crack the open water is darker than the snow.
    look = Look()
    view = View(120, 38)
    pg = Page(lehmer(1))
    o = Orbit()
    ren = Renderer(look)
    R1, G1, B1 = ren.render(pg, view, o.pos)
    _, hit = pick(pg, view, o.pos, 60, 19)
    cam = Cam(o.pos, view)
    vx, vy, vz = hit.x - cam.p[0], hit.y - cam.p[1], hit.z - cam.p[2]
    depth = vx * cam.f[0] + vy * cam.f[1] + vz * cam.f[2]
    col = ((vx * cam.r[0] + vy * cam.r[1] + vz * cam.r[2]) / depth * cam.sx + 1) / 2 * view.cols
    row = (1 - (vx * cam.u[0] + vy * cam.u[1] + vz * cam.u[2]) / depth * cam.sy) / 2 * view.rows
    sky = ren.layer.BG[5]
    snow_px = [sp[0] for sp in ren.layer.sheet if sp[4] == 1]
    snow_lum = sum(R1[i] + G1[i] + B1[i] for i in snow_px) / (3 * len(snow_px))
    t, _o = snapshot(pg, 3.0)
    ren.render(pg, view, o.pos)
    R2, G2, B2 = ren.R[:], ren.G[:], ren.B[:]
    ren._water(pg, R2, G2, B2)                               # the open water alone, before the pieces cover some of it
    water = [w[0] for w in ren.water_px]
    water_lum = sum(R2[i] + G2[i] + B2[i] for i in water) / (3 * len(water)) if water else math.nan
    report("picture", abs(col - 60.5) < 1e-6 and abs(row - 19.5) < 1e-6 and (R1[5], G1[5], B1[5]) == tuple(sky)
           and snow_lum > 120 and water and water_lum < 0.75 * snow_lum,
           "click on cell (60, 19) meets the ice at (%.3f, %.3f), which projects back to (%.6f, %.6f); snow %.0f/255, "
           "after a crack %d water pixels at %.0f/255" % (hit.x, hit.z, col - 0.5, row - 0.5, snow_lum, len(water), water_lum))

    # 14. The key reader: Home, End, F1, F5, Shift+Up (also split across two writes) are dropped, never read as Esc.
    rfd, wfd = os.pipe()
    seen = []
    for seq in ("\x1b[H", "\x1bOH", "\x1b[F", "\x1bOP", "\x1b[11~", "\x1b[1;2A", "\x1b[<64;5;5M", "q"):
        os.write(wfd, seq.encode())
        seen += read_keys(rfd)
    os.write(wfd, b"\x1b[15")
    seen += read_keys(rfd)
    time.sleep(0.05)
    os.write(wfd, b"~\x1b[A")
    seen += read_keys(rfd)
    os.write(wfd, b"\x1b")
    seen += read_keys(rfd)
    time.sleep(ESC_WAIT + 0.05)
    seen += read_keys(rfd)
    os.close(rfd)
    os.close(wfd)
    report("key reader", seen == [("mouse", 64, 5, 5, True), "q", "up", "esc"],
           "special keys dropped, split F5 dropped, lone Esc read after %.2f s: %s" % (ESC_WAIT, seen))

    # 15. The embedded HDR is the page's own, and it puts the sun where the page's SUN says (hdr-check.mjs).
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), TEX_DIR_REL, "winter_lake_01_1k.hdr.b64.txt")
    if os.path.exists(path):
        raw = base64.b64decode(open(path, encoding="ascii").read())
        W, H, data = decode_hdr(raw)
        s = hdr_sun(W, H, data)
        ang = math.degrees(math.acos(min(1.0, s[0] * SUN[0] + s[1] * SUN[1] + s[2] * SUN[2])))
        same = bake_env(path) == unpack(ENV_DATA, 4, ENV_W * 4)
        report("HDR", ang < 0.01 and same, "brightest 0.05%% of %dx%d pixels %.4f deg from the page's SUN; re-baked ENV_DATA %s"
               % (W, H, ang, "byte-identical" if same else "differs"))
    else:
        print("SKIP  HDR: %s not found" % os.path.normpath(path))
    return 0 if ok else 1


def bench(frames, args):
    W, rows = scene_size()
    look = Look()
    ren = Renderer(look)
    page = make_page(lehmer(7), args)
    orbit = Orbit()
    clock = [0.0]
    out = []

    def run(label, n, step=True, turn=0.0, half=False):
        view = View(W, rows, half)
        tim = {"sim": 0.0, "render": 0.0, "encode": 0.0}
        t0 = time.perf_counter()
        for _ in range(n):
            a = time.perf_counter()
            if turn:
                orbit.rotate_left(turn)
            if step:
                clock[0] += 1 / 30
                page.frame(clock[0] * 1000)
            orbit.update()
            b = time.perf_counter()
            fr = ren.render(page, view, orbit.pos)
            c = time.perf_counter()
            to_ansi(fr, view, status_lines(page, clock[0], W, False, 0, half))
            d = time.perf_counter()
            tim["sim"] += b - a
            tim["render"] += c - b
            tim["encode"] += d - c
        total = time.perf_counter() - t0
        out.append("%dx%d %-44s %5.1f fps (%s ms per frame)" % (W, rows + STATUS_ROWS, label, n / total,
                   ", ".join("%s %.1f" % (k, v / n * 1000) for k, v in tim.items())))
        print(out[-1])
    run("intact lake", frames, False)
    page.key_enter()
    run("t 0..1.5 s: cracks run out, the middle breaks", 45)
    while clock[0] < 5:
        clock[0] += 1 / 30
        page.frame(clock[0] * 1000)
    run("t 5 s on: %d pieces floating" % len(page.pieces), frames)
    page.key_enter()
    while page.growing:
        clock[0] += 1 / 30
        page.frame(clock[0] * 1000)
    run("a second hole: %d pieces floating" % len(page.pieces), frames)
    run("looking around (camera moves every frame)", max(10, frames // 3), True, 0.02)
    run("looking around, half-width fallback", max(10, frames // 3), True, 0.02, True)


def main():
    global CONTROL
    ap = argparse.ArgumentParser(description="A frozen lake that cracks where you click, in the terminal.")
    ap.add_argument("--force", type=float, default=1.0, help="Hole size, %.1f..%.1f in steps of 0.05 (default 1)" % FORCE_RANGE)
    ap.add_argument("--water", choices=["calm", "breeze"], default="calm", help="Water: calm (default) or breeze")
    ap.add_argument("--reduced-motion", action="store_true", help="as prefers-reduced-motion: cracks at once, still water")
    ap.add_argument("--seed", type=int, help="seed the randomness (crack shapes, Enter's spot) for a repeatable run")
    ap.add_argument("--at", type=float, metavar="T", help="press Enter at t = 0, print one plain-text frame at T seconds, exit")
    ap.add_argument("--dump-crack", action="store_true", help="print iceCrack/slabFrom results as JSON lines (twin check)")
    ap.add_argument("--dump-session", action="store_true", help="print scripted page sessions as JSON lines (twin check)")
    ap.add_argument("--selftest", action="store_true", help="run the self-checks (exit 0 pass, 1 fail)")
    ap.add_argument("--selftest-control", action="store_true", help="self-checks with the water drag reversed: must exit 1")
    ap.add_argument("--bench", type=int, metavar="FRAMES", help=argparse.SUPPRESS)
    ap.add_argument("--bake-textures", metavar="DIR", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if not FORCE_RANGE[0] <= args.force <= FORCE_RANGE[1]:
        ap.error("--force must be between %.1f and %.1f" % FORCE_RANGE)
    if args.at is not None and not 0 <= args.at <= 600:
        ap.error("--at must be between 0 and 600 seconds")
    if args.selftest or args.selftest_control:
        if args.selftest_control:
            CONTROL = True
            print("control run: the water drag pushes instead of damping, the checks must fail")
        sys.exit(selftest())
    if args.dump_crack:
        write_safely("\n".join(dump_crack()) + "\n")
        return
    if args.dump_session:
        write_safely("\n".join(dump_session()) + "\n")
        return
    if args.bake_textures:
        write_safely(bake_textures(args.bake_textures))
        return
    if args.bench:
        bench(args.bench, args)
        return
    if args.at is not None:
        W, rows = scene_size()
        if W < MIN_W or rows < MIN_H - STATUS_ROWS:
            print("Make the terminal at least %dx%d." % (MIN_W, MIN_H))
            return
        page = make_page(lehmer(1 if args.seed is None else args.seed), args)
        clock, orbit = snapshot(page, args.at)
        view = View(W, rows)
        fr = Renderer(Look()).render(page, view, orbit.pos)
        text = [s.rstrip() for s in status_lines(page, clock, W, False, 0, False)] + to_text(fr, view)
        write_safely("\n".join(text) + "\n")
        return

    # Everything that can fail is built before the terminal changes, so nothing here can strand it.
    rand = random.random if args.seed is None else lehmer(args.seed)
    page = Page(rand, time.monotonic() * 1000, args.reduced_motion)
    page.set_force(args.force)
    page.set_water(args.water)
    orbit = Orbit()
    ren = Renderer(Look())
    out = sys.stdout
    fd = sys.stdin.fileno()
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(fd)

    def enter():
        if old:
            tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG + (MOUSE_ON if old else ""))
        out.flush()

    def leave():
        if old:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
        out.write((MOUSE_OFF if old else "") + "\x1b[0m\x1b[2J\x1b[?25h\x1b[?1049l")
        out.flush()

    redraw, suspend = [False], [False]

    def on_suspend(signum, frame):            # Ctrl+Z: only note it; the loop suspends between frames
        suspend[0] = True

    def do_suspend():                         # give the shell a clean terminal, take it back on fg
        suspend[0] = False
        leave()
        signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        os.kill(os.getpid(), signal.SIGTSTP)  # stops here until the shell resumes us
        signal.signal(signal.SIGTSTP, on_suspend)
        enter()
        redraw[0] = True

    if old and hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, on_suspend)
    enter()
    view, size, paused, half = None, None, False, False
    fps, slow, quick, frames, acc, clock = 0.0, 0, 0, 0, 0.0, 0.0
    down = None                               # a press in progress: (col, row, time, dragged)
    try:
        while True:
            if suspend[0]:
                do_suspend()
            now = time.monotonic()
            W, rows = scene_size()
            if (W, rows, half) != size or redraw[0]:
                size, redraw[0] = (W, rows, half), False
                out.write("\x1b[0m\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG)
                view = View(W, rows, half) if W >= MIN_W and rows >= MIN_H - STATUS_ROWS else None
            for k in read_keys(fd) if old else []:
                if isinstance(k, tuple):
                    _, b, x, y, pressed = k
                    if b & 64 or not view:
                        continue                  # the wheel is ignored (+/- zoom instead)
                    col, row = x - 1, y - 1 - STATUS_ROWS
                    if b & 32:                    # motion with the button held: look around, as a drag on the page
                        if down:
                            orbit.drag(col - down[0], 2 * (row - down[1]), view.PH)
                            down = (col, row, down[2], True)
                    elif pressed and b & 3 == 0:
                        down = (col, row, now, False)
                    elif not pressed and down:
                        # pointerup: a tap only if it did not move and took under 450 ms (line 702)
                        if not down[3] and now - down[2] <= 0.45 and 0 <= row < view.rows:
                            hit, plane = pick(page, view, orbit.pos, col, row)
                            page.tap(hit, plane)
                        down = None
                    continue
                if k in ("q", "esc"):
                    return
                if k == " ":
                    paused = not paused
                    page.last = now * 1000
                elif k == "enter":
                    page.key_enter()
                elif k in ("left", "right"):
                    orbit.rotate_left(0.25 if k == "left" else -0.25)
                elif k in ("up", "down"):
                    orbit.rotate_up(0.12 if k == "up" else -0.12)
                elif k in ("+", "="):
                    orbit.dolly(ZOOM_STEP)
                elif k in ("-", "_"):
                    orbit.dolly(1 / ZOOM_STEP)
                elif k in ("[", "]"):
                    page.set_force(slider_value(page.settings["force"], 1 if k == "]" else -1))
                elif k == "w":
                    page.set_water("calm" if page.water_speed > 0.2 else "breeze")
                elif k == "r":
                    page.reset_lake()
            if not view:
                out.write("\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dmMake the terminal at least %dx%d." % (HUD_BG + HUD_FG + (MIN_W, MIN_H)))
                out.flush()
                time.sleep(0.3)
                page.last = time.monotonic() * 1000
                continue
            if paused:
                page.last = now * 1000
            else:
                clock += page.frame(now * 1000)
            orbit.update()                        # controls.update()
            fr = ren.render(page, view, orbit.pos)
            out.write(to_ansi(fr, view, status_lines(page, clock, W, paused, fps, half)))
            out.flush()
            spent = time.monotonic() - now
            frames += 1
            acc += max(spent, 1 / FPS_CAP)
            if acc >= 0.5:
                fps, frames, acc = frames / acc, 0, 0.0
                # Below 12 fps the picture is traced at half width; above 22 it goes back.
                slow = slow + 1 if fps < 12 else 0
                quick = quick + 1 if fps > 22 else 0
                if not half and slow >= 2:
                    half, slow = True, 0
                elif half and quick >= 4:
                    half, quick = False, 0
            time.sleep(max(0.0, 1 / FPS_CAP - spent))
    except KeyboardInterrupt:
        pass
    finally:
        if old and hasattr(signal, "SIGTSTP"):
            signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        leave()


# ---------- baked data (generated: python3 icebreak.py --bake-textures ../../ThreeJS/ThreeJSIceBreak/textures) ----------
# PHOTO_DATA: winter_lake_01_4k.jpg, the band -15..+25 degrees all the way round, 540 x 60, sRGB bytes. ENV_DATA:
# winter_lake_01_1k.hdr box-filtered to 64 x 32, RGBE. SNOW_DATA: snow_02_diff_2k.jpg, one 2 m tile at 64 x 64.
# WAVES_DATA: waternormals.jpg at 128 x 128. All packed with PNG's Sub filter, zlib and base64.
PHOTO_DATA = """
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
"""
ENV_DATA = """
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
uF8e9RHDQlnphbIKnt+31pM37M/kr589ZhhnP/zQQ+75vz1trvzov8zbbl+TWw+O5IeXCzn083e7KzuFfOfbL5pDa6nGuHvf+1vu
ahnLdJLLKz+8LNuw8wjzlq2RK9uV/PbhR9zrV7bBBYVcmoSy26SIEKnYINGY5JhHUIGM1/BRphn/8bUnzT0PP/UEuZ0xIAtr6duJ
fPTIEUe/TopN+BWwBV6FM0ruUuXQq5NK/m8DPJPPNQ6Qe4Ew6cNe66mTmyFnBh8fjoby04dWJRvAYljjy8c+b247kMkbRoEsRcRv
LRd3Wrk0MzKFXvctZXLP29bk+9/9V3Pnz6zL06deMmuHbnUHl2K5MmvlLXf9hvvvc7lc2UQMnJby4U980h373GcMfTxHrL/nDz7m
ZjNwZZtA9kzOfPlJY42P3dLJbrqSSmM64vT7/+TPnmAE05xMn4HL4XcBOOWBDx52+eULUk13NQZW4MFd+Nal3Vq2K18vJIiP5NJe
YmQE+XvASkSOh/+mgyXEt0yGK0M5t7ktz//lSbMMsI1iJ/v6Ru68tSdn/v6fjQPH3Peeu1yBOc/utsIxr3zvZfPquYm8+5673dlr
BeY18tKrBTMVOfzgg475w/NffcaUwPfGzMl9H3/UzZAXlHPkQG0kE9eXPOjJX33hSRYXWp0Exu3VjczP6rKQP3/2xKcmu7uyfvAm
ecvb3wq+N3LmG88bzX8Q3/74ox9y+XYrZy/PZBk8/dXTp8zv/t59jjVGHJWysnoT8I/YNN3SnLLc2ZS1lXXpr98sG1ubcv7i6zI4
8FPSLt3kRnZLXvr2Nwxz3f7SmjtoL5m7f/nt8tTJ02YNMt8yMvKe24089Xf/bt68GsvVMpALdSy//s5fccv79surV0r52V/8VXf+
7I+lhZ63d7bk7LmrYuJUfu0dvyQv/8//ys/d8Va3esvt8rWvf9Ocv3AZMbUvh26/TV7/yY81r/mjIw87O70qK+vLcukHP5Ann/3W
mLk0E17nE2uN41q58ruzWmsx77Mm0txWNDbZrrZ2vh6nfjkWPMN8xZDLOF/gdW2YTzAvxlhmtf041BxzAN9IkP9G/I0LqgEHs15g
3ihaqxSIucx/8wpci3jDmMM6peXV+lpF41TN34jVTAkjcrNoXq31HDiypU+nGbgqB/cFWpN95uQLY27SS8O6uPWdCgqstYTXgdXx
kegGIb9b9CC08AIXzLZlMFzV+MeakT7H+sWEvifAnJO5pboddMaqifroI/9PESOjTjcczzrPl3pO90O5CuRcmp9gW8zTfF3qazat
9RvkYwjcJeJyazlPrHuOk9DLpvYKOknhRTQN5BmfODOmjbS2p/xdbcjLaF1ou74Ic+DI9zu07jOaJ1Ee6pZ7oO/4/k+guaLyidbm
nn4oE2sV6jaLjNo1Q54UxjH4I1JoUeaw81Hf1Gh9/sULW8uJLTxsuLeuD+Noc8jNfJ56iRF7mTs10A1zz0ZzdIV4199qtRyOoaPx
iRfGVjeqBZ1K6tQ+yIeh7JhYZ50nYddUcjq2Ji7YAxCfJxfYl8rmQq0VyKd8z/c1nO+DGM9BzCUof9n4XCmOfa1LmZLY536J1oGL
Oh42bzUE6aU1PPfX+D6O9nkwoEYOTBWaMFGeZK6epaFixvdnuvZFh/EI+zz69D+MfZ/N6JxWn1nVD4tfY53KaDSGdv0z/NH/Q5XJ
aR3KOBhriIm6Pkjg63d9u+36QN0vyJ9oLU3798UajyX2AaLI74U9Ge+HXj6jOZyoFN6/rM5Jc2pNb7t9q32pSx/vyClat9NPGu7R
28CqbWJ5/MSLY/oL98Z+U93hXf0EAgf0MRtoT8O3f3y961jvBX5cXtbKkVo3wZYJrjnASrvST2xXH4Yql99DqzU25I3BhoGPzw38
iGsTt+QM8kCw1/Exavuy8TGsRu1hu8atUd6mxVvlP44NMW+JPXD9DPls2WGYNcsQmChK5Duozx575sVxY70da+1n+HyeuIs6PWGD
13uUin3K6fWlrNmyD1EjH0v03RTzFq3v6S26qoH2Pr29VKau10A+1p5H6O3ud+8UkhXmJLcQiyHwRx8I4lD7h8QfdTlDnpoAM7bx
PtWqXweQhf2nSGaIG4N+pH2XyTRXH3XMh/BuBp44+vR3xuShQHPkBrdr3+eyvv/FzzBIFa8h9DgHxxLXLepxyjdMA7m6NdP6lphd
Bp/PEacS1Prap8SYOeqDAXRTFAXsHSNvLGSZvR3sgz2JBDVyqM50Q9+denC+Z+Nbd0bxSF+hSRrbKN5msznWjmQOPfRjr9swjDQG
BMDA7rzRkHXTCnNX8FTpe18J6qcWdfqRz39zHEf0F6MyKVNi3Rp6SBmAsWaENXPkZr000j4R4yj/hXgvMqi1kZsytjGGsXYcoo6n
F7HnxzqRvQ/fd4JtYKP5HLUq8v8echPmBlw7jMMuRnU0y210vO3PJQLv912vzXYc1oDzJsh5lyF8ibieYwMD2MKCh5mvFFiH+yQV
LfdD8GokV1FbULejYV8+8tnnxpyWvYkp8MZ/sWkUq1XNHC/WfVMV9AH2PNiXSZHDbqGwpk8N8J12nCFGs1+2jLyftmGeQl4coBZa
yEU9TaaUHzltbwCfipXPM2BgEVO74wr1GXIG/Yv9KPZT984u/EmF1mXsLTr49RKwt7m9izrey04eurabA4uR7z/DbsvwhXnu86Yl
1GcPf+70mP01xkSNQa3nGNYmPGtIyXPwowZ6bLGxAfCet54hw6DLrazvE7NvTN7iHIN+JjVsT1noG0VZa1+TMGdtaxRTwGEUaqya
ARPETy+L1Xd2UU/TvxkPiRx1jyDe6+OyXxdFvldasTfbVlpvttr3rHRv5F/2c4jDvLaqe+qKvENOJWf8/tG/GDv1Kd8fD4zPgZTv
mK/Ah7h23fXHmNdkwDdzXeJGuQYcxTxL89HGaQ7GORh70gS+HcU6P/16Bt9n/t9ovlarP/izoVBzYM5BjqAeyc+as3IN5hfQD/Fc
w15LffYUE40zFeoYJgnko7XRQK7tzJS32EvnGK7NWMB4Qr3Pi1b1w77OBz7xxbHPY0XjDjmdfka7jAbpXv89UBl8PNJ+M8cE/uyF
6+q5Qe3zwLnKaHTtIWom5ge8PwUXE8c96I9+VDMPot4YRX1DXfXZRy1pgBH2BRPkB+Qn9gumzG/pU+A6chE59eKVLbUzbdQDpy4P
MtmY5J2+jOrTwdcMz49QJ7EfxX4wsUp83j/+ylj7x5AlZRxhLm2Nysc8TvNABhXogfVKhDmItyzSg0LtoVXgmiG4l30K9qcmwB9j
AXt/t928Jpc3J8oN9N9BL9W+5oFRJjuoGxWLxmh+wnyO8tOfCu2tisrGHJYgoU8w9wxDHwOZMyd6luLPLIlp2pgcQp2tDjM5f3VH
NqeFYp+5AbEYA5NJnKjO7//UybGeBymfRz6foDIW56qaJ/kzuxvPv6Lu7Ip7ZTzhmEDPMCKdl3hb9B2CRf7VncvsnWvSR0isZJPu
7LTV8zfZO2+oGp/TGH/kpvLBTbRXl0IoPsv1PMTvR+sixiyeuUCXU2CxKCvdP89d/Fr+rIK2fuizp8dG8xOj9ZSeteK507rWn11o
atKdayonkHOAK9YV9BPuibHSn5+03pbd2aHyuVucIy2iu+fNhTptl/vqOarz+VcXhm84x/bjTHfe7M9mbadOHzD8WbSoX1u3eD/Y
iz2ss31e6c+muYP/B131Als=
"""
SNOW_DATA = """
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
"""
WAVES_DATA = """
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
snYY8byk41idQnC3I+GRO38kuHs2pQeyXzrPlfGHMFl3dM9aNIOERdKeA0PbleMe7O16cFQfjjefgWlNa02FJjJAicgPx+K/nqu2
c/HRoUhyyCzcJw5UNUW3sEFnasmBnnHT7IIP7xOxJn/dM9wqpwHXKR1NNRqQJe4XFJehkYGjO2JZWa3YIhQHg5hre7wdzuNwlsj/
F3Edup3iJi4NmXIqArtCi2RsvhPC0kab5sykEU8mLI1Qb9BNZtPC5gGgRDok8oOmWCs6wkUYm3XLw5rUW3f071BiZTBmIvqYfNh0
cxJcl/yxoZZY8yy5m0ZbxqrYoABHwZ+408MQYGVotNbmyt7IPGwicjpGt2KHDv1Ccrgzx5WsVoMuogsD+Sy6OrXnQXCnIBez4VOX
bNrx8ZoPitUUzT65LAnf0mpAAS+7hFeEoYytdqBaGCvQEesdLA6LCXZwwC2E+v+klVhNJxWNWvPCj1qv+fkLQb3OL/iHlwev+fmX
O+p1fsE/vq685ufHDXidX/Dcq9prfj5sqdf5BV/+aeM1P18ExOv8gi/+695rfn7mhvo9zi94+p3Wa35+sude5xc8fbP3mp8/663X
+QVfeKP1mp8vQ+p1fsGzbw9e8/PDCfc6v+Bb/117zc9nBfU6v+Dl/2y95ufziHqdX/Dj37Re8/MLNxnncX7Bv90avObnTxV4nV/w
6x90XvPzk9Z6nV/w77c6r/n5I2K9zi/47Vut1/z8Raa9zi9478XBa37+gSBe5xf88GvSa37+ZAde5xf85LvKa37+47u91/kFP/u+
8ZqfXyWJ1/kF794YvObn24x7nV9w+9vKa34+C6jX+QW3XtNe8/N7Q7zOL3j7lvaan79Pidf5Be9+W3rNz38IXvM4v+D2l3uv+fnH
PfE6v+A7X5Ne8/NHofU6v+CZpzuv+fl9Bl7nF3zp5d5rfr5OrNf5BV+90XvNzw9j4nV+wat/23rNz08j5nV+wXeekV7z8/GL9Dq/
4MZN4zU/n7qJcY/zC/7+n5XX/HwzlV7nF7xwW3vNz593sdf5BS+9abzm56+V8Tq/4F9e1F7z8092xOv8gluvGa/5+dwQr/MLXrpl
vObnjzrqdX7BN38hvebn59R6nV/w0g3pNT//Wki9zi945RntNT//yXHsdX7Bs9+VXvPzR2ngdX7BN77UeM3PzyT3Or/g5lcGr/n5
syX1Or/gre9Zr/n51yvqdX7BD28ar/n5j5bc6/yCmzeN1/x8lB9e5xf86BXjNT9fuiFej/ML3npee83PTzR4nV/wykvaa34+6mGv
8wu+9bzymp+fS+J1fsEPXjNe8/OPUup1fsHNnxuv+fllTr3OL3jzfe01P/9TxyOv8wve+I/Ba34+Xxuv8wte+XXvNT+f7Y3X+QWv
vm285ufzNfU6v+Dd29Jrfv5qF3idX/DL9zqv+fkftInX+QXvvy295ucnO+J1fsGP/0l5zc9/al57nV/w+g3tNT//849yr/ML/gSU
nhP9
"""


if __name__ == "__main__":
    main()
