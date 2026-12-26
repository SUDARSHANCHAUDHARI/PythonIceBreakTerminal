# PythonIceBreakTerminal

**Web version:** https://icebreak-three.sudarshantechlabs.com

![License: MIT](https://img.shields.io/badge/license-MIT-green) ![Python 3](https://img.shields.io/badge/python-3-blue) ![Terminal](https://img.shields.io/badge/platform-terminal-lightgrey)

> A snow-covered frozen lake that cracks where you click, its broken pieces tipping, bobbing and floating in the open water, drawn in the terminal with 24-bit colour upper half blocks (two square pixels per cell, the same renderer as [PythonShatterPaneTerminal](https://github.com/SUDARSHANCHAUDHARI/PythonShatterPaneTerminal)).

PythonIceBreakTerminal is the terminal version of the ThreeJS IceBreak. Lake ice 12 cm thick, under 1.5 cm of snow, lies in a photographed frozen lake at dusk. Click the snow or press Enter and it cracks. The cracks are the page's own `iceCrack()`: 8 to 13 jagged spokes joined by 3 to 5 partial jagged rings. They run out from the tap at 6 m/s. Water soaks into the snow along them. The middle then breaks free and floats with the page's own buoyancy physics (`stepPiece`, four substeps per frame): each piece settles 11.454 cm deep with its snow level with the unbroken ice. It is a single Python file with no dependencies, for anyone who wants a breaking ice simulation in a terminal window.

## Overview

`icebreak.py` runs the same scene logic as the three.js page, ported line for line from its twin, [ThreeJSIceBreak](https://github.com/SUDARSHANCHAUDHARI/ThreeJSIceBreak). The port covers:

- **Physics:** `stepPiece` and `slabFrom` (lines 166-208).
- **Cracks:** `polyArea`, `iceCrack`, `inPoly`, `polyBox`, `segsCross`, `polysOverlap` and `cellOverOpenWater` (lines 210-342).
- **The edge texture:** its random bubbles (lines 500-514), which are the page's first 1500 `Math.random` calls.
- **Breaking and input:** `crackAt`, `drawSeg`, `uploadCracks`, `addWall`, `breakOut`, `push`, `resetLake`, the tap handler, the Enter key and the panel (lines 534-758).
- **The frame loop:** `frame()` (lines 773-794).
- **three.js r170 maths:** the methods they call, with the same operation order. These are `Vector3.applyQuaternion`, `crossVectors`, `lerp`, `divideScalar`, `Quaternion.setFromAxisAngle`, `multiplyQuaternions`/`premultiply` and `normalize`.

The seeded rand is the minimal standard generator used by the page's checks (s = s x 16807 mod 2^31 - 1).

The maths is pinned. Both sides call fdlibm's `sin` and `cos` and V8's `hypot` algorithm (`js_sin`, `js_cos` and `js_hypot` in Python; the twin installs the same `sin` and `cos` into `Math`). V8 and CPython round differently in the last bit, and a piece's wet depth is clamped. So a one-ulp difference in `hypot` changes the piece positions after a few hundred frames.

Each terminal cell is an upper half block `▀` with its own top and bottom colour, so every cell holds two square pixels and the frame reads as a small picture rather than letters. Four textures are baked into the file:

- the lake photo's band from -15 to +25 degrees, all the way round, at 540 x 60;
- the HDR, box-filtered to 64 x 32 (RGBE);
- one 2 m tile of the snow colour map at 64 x 64;
- the water normal map at 128 x 128.

## Features

- Lake ice 12 cm thick under 1.5 cm of snow. Densities: ice 917, snow 300, water 1000 kg/m^3. Gravity 9.8 m/s^2 (lines 159-161).
- The unbroken sheet floats with its top at y = 0, so the water sits 2.05 cm below it (line 162).
- Water drag: 1.6 per second on velocity and 2.4 on spin (line 163).
- The page's frame step: dt capped at 1/20 s, four physics substeps (lines 773-794).
- Cracks: hole radius (0.55 + 0.35 x random) x Hole size (line 542).
- The cracks run out at 6 m/s (line 771). The middle breaks free once they reach 1.3 x the hole radius (line 783).
- Pieces: only cells within 6.3 m of the middle break out, at most 420 pieces. A cell under 0.004 m^2 opens water but floats no piece (lines 538, 607-647).
- Taps count within 4.6 m of the middle (line 538):
  - a tap on a piece pushes it down by 0.5 m/s;
  - a tap on open water rocks the pieces within 1.2 m;
  - a tap on unbroken snow cracks it there.
- Enter: a crack at a random point within 2.5 m of the middle, never in a hole (lines 726-733).
- Hole size slider: 0.5..1.6 in steps of 0.05, default 1 (line 110).
- Water:
  - Calm: time speed 0.2, distortion 0.5.
  - Breeze: time speed 0.7, distortion 1.8 (lines 751-758).
  - The open water is a disc of radius 6.6 m (line 405).
- Camera:
  - 45 degree vertical field of view, starting at (-2.2, 2.3, 5.6) and looking at the middle (lines 350, 672).
  - OrbitControls limits: distance 2.5..10 m, polar angle 0.4..1.38 rad, damping 0.05 (lines 664-671).
- Light:
  - The 1k HDR `winter_lake_01_1k.hdr` (Poly Haven "Winter Lake 01", CC0) as the environment.
  - A sun from the HDR's brightest 0.05%, colour 0xffe0c2, intensity 1.3 (lines 351, 387).
  - ACES filmic tone mapping at exposure 1 (lines 148-149).
- Snow: Poly Haven "Snow 02" (CC0), one tile per 2 m, on a 16 m square that fades out between 6.8 and 7.9 m (lines 420-426, 441).
- Status lines: frozen or cracking or broken, piece and hole counts, hole size, water, time, fps, paused.
- Follows the terminal size and rebuilds its tables on resize, down to a 40 × 16 minimum. The frame loop is capped at 30 fps. Below 12 fps it traces half the columns, and goes back above 22 fps.
- A snapshot mode (`--at`) that prints one plain-text frame and exits, with the size settable through `COLUMNS` and `LINES`.

## Usage

```sh
git clone https://github.com/SUDARSHANCHAUDHARI/PythonIceBreakTerminal.git
cd PythonIceBreakTerminal
python3 icebreak.py
```

The picture fills the terminal and follows it when you resize the window. Quit with `Q`, `Esc` or `Ctrl-C`; the terminal is restored on the way out. Tip: shrink the terminal font (`Cmd -`) for more detail.

## Keys

- click: crack the snow there, push a piece down, or rock the pieces near open water (a press that moves, or is held over 450 ms, is not a tap, as on the page)
- drag: look around
- `Enter`: crack the ice at a random spot near the middle
- `Left` / `Right`, `Up` / `Down`: look around
- `+` / `-`: zoom in / out (one wheel step); the mouse wheel itself is ignored
- `]` / `[`: Hole size +/- 0.05, kept in 0.5..1.6
- `W`: water Calm / Breeze
- `R`: Freeze it again
- `Space`: pause / resume
- `Q` or `Esc`: quit

## Options

- `--force F` (Hole size, 0.5..1.6, default 1), `--water calm|breeze` (default calm): the panel.
- `--reduced-motion`: as the page under `prefers-reduced-motion`. Cracks appear at once and the water stands still.
- `--seed N`: seeds the cracks and Enter's spot with the Lehmer rand above, for a repeatable run. Without it the live program uses `random.random` (the page uses `Math.random`).
- `--at T` presses Enter at t = 0 (seed 1 unless `--seed`), steps at 1/30 s to T and prints one plain-text frame. The frame is 2 status lines plus the picture as an ASCII ramp, with no escape codes. It is repeatable.
  ```sh
  python3 icebreak.py --at 3
  ```
- The frame size follows the terminal. Set `COLUMNS` and `LINES` to pick a size, for example `COLUMNS=120 LINES=40 python3 icebreak.py --at 3`. The smallest size is 40 × 16.
- `--selftest`, `--selftest-control`, `--dump-crack`, `--dump-session` (JSON lines for the twin).
- Hidden:
  - `--bench N`;
  - `--bake-textures DIR`, which regenerates the embedded texture data from the page's `textures` folder. It decodes the JPEGs with macOS `sips`.

## Requirements

- Python 3, standard library only. Nothing to install.
- A terminal with truecolor (24-bit) support, such as iTerm2, Kitty, WezTerm, Ghostty or Windows Terminal.
- The keys and mouse need a POSIX terminal (macOS or Linux). Elsewhere the scene runs without them.

## How It Works

- **Scene logic.** The page's cracking, breaking, buoyancy and frame code is ported line for line, with every `Math.random` call in the page's order. `checks/js-twin.mjs` runs the page's own code next to it and compares the results. They match to the last bit.
- **Pinned maths.** Both sides use the same fdlibm `sin` and `cos` and V8's `hypot`. The page itself is unchanged.
- **Surroundings.** The lake photo is mapped as `GroundedSkybox` maps it: a flat floor 5 cm under the ice, then a sphere. It is shown without tone mapping, as on the page.
- **Snow.** Each pixel is the Snow 02 colour, lit two ways:
  - by the HDR, as an ambient cube;
  - by the sun, as Lambert, then ACES.
- **Cracks.** The page's crack canvas is kept as the strokes `drawSeg` records. The strokes are painted at 6.25 cm per texel. The slush they leave darkens and blue-tints the snow, and reflects a little of the sky.
- **Water.** A port of three.js's `Water` shader:
  - four scrolling samples of the normal map;
  - the sun's glint and diffuse light;
  - Schlick reflectance with rf0 0.3;
  - the mirror image displaced by the normal.
  The mirror holds the sky only: pieces and walls are not reflected.
- **Pieces.** Each piece's snowy top, with the cracks drawn where it was cut from, and its cut sides are depth-tested. The sides carry the page's edge texture (lake ice, bubbles, the wet line and the snow), averaged across each row, since a terminal pixel is wider than a bubble.
- **Not reproduced.** The snow's normal and roughness maps and the shadows are not reproduced.
- **Speed.** Measured at 120 × 40 on an M4 Pro, uncapped, over several `--bench 90` runs:
  - 314-358 fps with the lake intact;
  - 207-212 fps while the cracks run out;
  - 202-227 fps with 27 pieces floating;
  - 124-126 fps with 63 pieces floating;
  - 30.6-31.9 fps while the camera moves every frame (53-54 fps at half width).
  The live program is capped at 30 fps.

## Checks

```sh
python3 -B icebreak.py --selftest            # exit 0, about 3 s
python3 -B icebreak.py --selftest-control    # exit 1
node checks/js-twin.mjs                      # exit 0, about 2 s
node checks/js-twin.mjs --control            # exit 1
```

`checks/js-twin.mjs` needs the twin checked out at `../../ThreeJS/ThreeJSIceBreak` (it also loads that repository's `checks/vendor/three.module.js`). It was run with Node 26.

## Tech Stack

- **Language**: Python 3, standard library only — no `pip install`, no `requirements.txt`
- **Rendering**: 24-bit ANSI escape codes, one upper half block `▀` per cell with separate top and bottom colours
- **Input**: `termios` and `tty` for cbreak-mode keys and SGR mouse reports, both optional — without them (Windows) the scene runs without keys
- **Maths**: jagged spoke-and-ring cracks, polygon overlap tests, column-sampled buoyancy with drag, quaternions, fdlibm `sin`/`cos`, V8 `hypot`, the three.js `Water` shader and ACES tone mapping. All of it is ported from or matched to the three.js twin.
- **Build**: none

## License

MIT © 2026 Sudarshan Kishor Chaudhari (SudarshanTechLabs) — see [LICENSE](LICENSE).

---

## About

I'm Sudarshan Kishor Chaudhari, a Senior Quality Engineer, Test Automation specialist, and AI systems builder based in Bangkok, Thailand.

I have 13+ years of experience in software quality engineering, working across SaaS, fintech, gaming, web, mobile, cloud, and digital signage platforms. My background combines hands-on test automation with QA leadership, test strategy, CI/CD, release quality, production investigation, and cross-platform validation.

Alongside my professional QA career, I run [SudarshanTechLabs](https://sudarshantechlabs.com/), my independent engineering and product lab where I design, build, test, and ship software across Android, web, AI, cybersecurity, developer tooling, and cross-platform applications.

### What I work on

- ⚙️ **Quality Engineering & Test Automation** — Playwright, Selenium, Cypress, Appium, API testing, automation frameworks, end-to-end testing, CI/CD, release gates, GitHub Actions, risk-based testing, and production validation
- 🤖 **AI Systems & Automation** — AI agents, multi-agent orchestration, MCP servers, AI-assisted QA, prompt tooling, developer workflows, automation systems, and Claude Code plugins
- 📱 **Mobile & Cross-Platform Applications** — Android applications built with Kotlin and Jetpack Compose, Google Play releases, automated build and publishing pipelines, and cross-platform development spanning iOS, web, Windows, and macOS
- 🌐 **Web Applications & Platforms** — Full-stack applications using Next.js, TypeScript, Firebase, Cloudflare, REST APIs, and modern web infrastructure
- 🛠️ **Developer Tooling & CLI Engineering** — Rust, Python, TypeScript, CLI utilities, multi-repository tooling, build automation, release tooling, and engineering productivity systems
- 🛡️ **Cybersecurity & Observability** — Threat detection, log analysis, security auditing, vulnerability assessment, monitoring, and security-focused developer tools
- 📺 **Digital Signage & Device Platforms** — Content validation, playback testing, device compatibility, production investigation, monitoring, and QA across diverse hardware and operating-system environments

My work sits at the intersection of quality engineering, automation, AI, and software development. I approach products with a QA mindset from the beginning: understanding failure modes, designing for testability, automating repetitive work, and building release confidence into the engineering process.

Through SudarshanTechLabs, I also build products and tools from idea to production, covering architecture, development, testing, CI/CD, automation, monitoring, and ongoing maintenance.

🌐 [sudarshantechlabs.com](https://sudarshantechlabs.com/) · 💼 [LinkedIn](https://linkedin.com/in/sudarshan-chaudhari) · 🐙 [GitHub](https://github.com/SUDARSHANCHAUDHARI) · ✉️ [sunny.sudarshan@gmail.com](mailto:sunny.sudarshan@gmail.com)
