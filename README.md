# Wolfy
**Wolfy is a Wolfenstein-style raycasting engine written in pure QBASIC.**

## Introduction

It started as my long-held "holy grail." The first programming language I ever used was Microsoft QBASIC, and from the beginning I wanted one thing: a raycaster in the style of Wolfenstein or Doom. The conventional wisdom said this simply wasn't possible. 

Because QBASIC is interpreted, its floating-point performance was dismal, and every attempt I came across confirmed it — frames rendered so slowly the result looked more like a glitchy slideshow than a game.

The closest I ever saw anyone get was Angelo Mottola's RTEngine from the late 90s, and even thatonly hit its speed by dropping into x86 assembly. The lesson seemed clear: if I wanted a fast raycaster, I had to abandon the language.

Then came Claude.

Like many who've embraced AI-assisted development, I knew how capable it could be when pointed at a well-defined problem, so I handed it my holy grail with a single rule: it had to be pure QBASIC. As it turns out, if you know exactly what to ask for, Claude does the job remarkably well. I asked for pre-computed trigonometry tables (the trick Wolfenstein used), a back-buffer for graphics, and a direct flush to VRAM. With those three things in place I was off to the races — the first build was already rendering faster than any pure-QBASIC raycaster I'd ever seen.

I should add a small caveat on "pure." QBASIC can be coaxed into a mode that lets you POKE bytes directly into memory and fire off interrupts, effectively the same role inline assembly plays in C. I count that as still within bounds, since no external assembler ever touched the code — only the QBASIC compiler did. The version I used was QBasic 7.1, the final release and the one that supports huge memory models. From there, I started chasing the things I'd always been told weren't possible in QBASIC, and one by one they fell.

I'd place the result somewhere between Wolfenstein and Doom — a genuinely capable raycaster, and the best-performing one I've ever seen come out of QBASIC. It isn't quite Doom, but then Doom was never a raycaster in the first place; it was a BSP-tree segment renderer, playing an entirely different game.

## Features

The engine currently supports the following features:

-   32x32 maps
-   Different maps far walls/doors/portals, ceilings, floors, lighting, and environmental effects 
-   Full-height, half-height, angled, and transparent walls 
-   Skybox 
-   Doors and teleports 
-   Fly and crouch 
-    X/Y mouse look (Y-look was something Wolfenstein and Doom never offered) 
-   Lighting system with environmental effects: light, dark, fog, heat, cold, radioactive zones, and distortion
-   PCX texture and skybox loading 
-   Support for 256 textures per wall, ceiling, and floor 
-   EMS memory (the extra 16MB really helps)

## Notes

-   Compiled with Microsoft QBASIC 7.1 PDS using HUGE memory model and QBX (`CALL INTERRUPT`).
-   `data.cfg` contains the wall, floor, ceiling, lighting, environment, and skybox maps.
-   `tmap.pcx` contains the textures, including the skybox texture.
-   Tested on NTVDM (Windows XP SP3) — **FAST**
-   Tested on DosBox-X (macOS) — **SLOW**

## Keys

| Key   | Description   |
| ----- | ------------- |
| W     | Walk forward  |
| A     | Strafe left   |
| S     | Walk backward |
| D     | Strafe right  |
| E     | Open doors    |
| SPACE | Fly           |
| SHIFT | Chouch        |
| TAB   | Map toggle    |
| ESC   | Menu          |
| ←     | Narrow FOV    |
| →     | Wide FOV      |
| ↑     | Tall blocks   |
| ↓     | Short blocks  |

---

If you have trouble with it, find a way to contact me, and I'll see if I can help. Enjoy!

