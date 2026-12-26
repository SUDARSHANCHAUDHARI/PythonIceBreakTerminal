# PythonIceBreakTerminal Repository Instructions

## Scope

PythonIceBreakTerminal is a single Python 3 script, `icebreak.py`. It draws a snow-covered frozen lake that cracks where you click, with the broken pieces floating in the open water, using 24-bit colour upper half blocks in the terminal. It uses the standard library only and has no build step. `checks/js-twin.mjs` is a Node script that compares it with its three.js twin. Do not add third-party packages (numpy included), a `requirements.txt`, a framework, a curses dependency, a backend or analytics unless the project owner explicitly asks.

## Behavior contracts

- Standard library only. `termios` and `tty` are optional: without them (non-POSIX) the scene plays without keyboard or mouse controls.
- The scene logic (the `PAGE` section, down to `END PAGE`) is a line-for-line port of the page's pure code in `ThreeJSIceBreak/index.html`, plus the three.js r170 vector and quaternion methods that code calls. The ported code is:
  - `stepPiece`, `slabFrom`, `polyArea`, `iceCrack`, `inPoly`, `polyBox`, `segsCross`, `polysOverlap` and `cellOverOpenWater`;
  - the edge texture's random bubbles;
  - `crackAt`, `drawSeg`, `uploadCracks`, `addWall`, `breakOut`, `push`, `resetLake`, the tap handler, the Enter key and the panel;
  - `frame()`.
- The port keeps the page's constants, function order, names (in snake_case), order of rng calls and floating-point operation order, so the same seed gives the same numbers in both. Keep the two in step, and never change the page to make the port pass.
- Do not use `sum()` on floats inside the port: since Python 3.12 it uses compensated summation and stops matching the page's plain `+=` loops.
- The `PAGE` code calls `js_sin`, `js_cos` and `js_hypot` (the `JS MATH` section), never `math.sin`, `math.cos` or `math.hypot`. The first two are fdlibm ports, and the twin installs the same functions into the page's `Math`. `js_hypot` is V8's `Math.hypot`. A piece's wet depth is clamped, so a last-bit difference in `hypot` moves pieces after a few hundred frames. The twin catches it: never swap them for `math.*`.
- The page calls `Math.random` 1500 times for the edge texture's bubbles when it loads, before any crack. three.js's `generateUUID` also uses `Math.random`, so the twin gives the page code its own seeded `Math`.
- Each terminal cell is an upper half block `▀`: foreground = top pixel, background = bottom pixel.
- The camera is the page's OrbitControls with no pan:
  - 45 degree vertical field of view;
  - start (-2.2, 2.3, 5.6);
  - distance 2.5..10 m, polar angle 0.4..1.38 rad, damping 0.05.
- The surroundings are the baked lake photo, mapped as `GroundedSkybox` maps it and not tone mapped.
- The snow, pieces and water are lit by the baked HDR and the sun, then go through ACES at exposure 1.
- The water is a port of three.js's `Water` shader. Its mirror holds the sky only.
- A click cracks the snow, pushes a piece down, or rocks the pieces near open water. Enter cracks near the middle. Cracks run out at 6 m/s. The middle breaks free when they reach 1.3 x the hole radius. The pieces float with the page's own buoyancy physics, four substeps per frame.
- Keys: arrows look around, `+`/`-` zoom, `[`/`]` Hole size, `W` water Calm/Breeze, `R` Freeze it again, `Space` pause, `Q`/`Esc` quit. A drag looks around. The mouse wheel is ignored.
- `read_keys` keeps `ESC_WAIT` at 0.25 s. Special keys (Home, End, F1..F12, Shift+arrows) and sequences split across reads are dropped, never read as Esc.
- Ctrl+Z only sets a flag; the loop leaves the terminal and suspends between frames.
- Two status lines sit at the top:
  - `ice break · broken · 36 pieces, 37 holes · hole size 1.00 · water calm`;
  - then the time, frame rate and keys.
- Everything that depends only on the terminal size and camera is built once in `Layer`. The live loop is capped at 30 fps. Below 12 fps it traces half the columns, and goes back above 22 fps.
- Moving the camera is the slowest case: about 31 fps uncapped at 120 × 40. Keep it above 30.
- `--at T` presses Enter at t = 0, runs the scene to T seconds in 1/30 s steps and prints one plain-text frame, then exits 0. It never touches terminal modes. The frame is:
  - no escape codes, one letter per cell from ` .,:-~=+*vxo%#&W@`;
  - the two status lines on top;
  - sized to the terminal (`COLUMNS` and `LINES` win).
- The live view needs at least 40 × 16; below that it shows "Make the terminal at least 40x16." instead of drawing. A resize rebuilds the size tables and keeps the scene running.
- On every exit (`Q`, `Esc`, Ctrl+C or an error) the terminal is restored: input mode, mouse reporting off, cursor shown, alternate screen left.
- Change the look only when the project owner asks, one part at a time.

## Verification

Byte-compile the script, run the self-checks and the twin check, and print snapshots before committing:

```sh
PYTHONPYCACHEPREFIX="$TMPDIR/pycache" python3 -m py_compile icebreak.py         # no __pycache__ in the repo
python3 -B icebreak.py --selftest                                              # exit 0, 15 PASS lines
python3 -B icebreak.py --selftest-control                                      # exit 1: the water drag reversed
node checks/js-twin.mjs                                                        # exit 0: --dump-crack and --dump-session match the page to 1e-9
node checks/js-twin.mjs --control                                              # exit 1: the page side cracks 1e-6 m further right
COLUMNS=120 LINES=40 python3 -B icebreak.py --at 3                             # exit 0: 2 status lines, then 38 rows of 120 characters
COLUMNS=30 LINES=10 python3 -B icebreak.py --at 1                              # exit 0: "Make the terminal at least 40x16."
COLUMNS=120 LINES=40 python3 -B icebreak.py --bench 90                         # frame rate: intact, cracking, floating, camera moving
```

`checks/js-twin.mjs` cuts the page's code out of `../../ThreeJS/ThreeJSIceBreak/index.html` (relative to this repository), between its `physics` and `visit counter` comments. It loads three.js from that repository's `checks/vendor/three.module.js`. It stops with exit 2 if the page, the vendor file, a section or a function is missing. If the page's code changes, port the change here and run the twin check again.

The live view, colours, keys and mouse only show in a real terminal, so ask the owner to run `python3 icebreak.py` and confirm. Do not use screenshots or recordings unless the project owner explicitly authorizes that exact action in the current request.

## Repository safety

- Use `SUDARSHANCHAUDHARI <sunny.sudarshan@gmail.com>` for Git operations.
- Stage files explicitly; do not use `git add .`.
- Never commit `.env*`, credentials, private keys, host-local state, or generated caches.
- Visibility is not decided yet. Treat everything committed here as if it will be world-readable.
- Do not add GitHub Actions workflows.
