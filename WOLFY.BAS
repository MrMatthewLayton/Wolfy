' WOLFY.BAS - Wolf3D-style raycaster for QuickBASIC 4.5
' Mode 13h (320x200x256), 32x32 textured map
' Controls: arrows / mouse to turn, ESC to quit
'
' Requires QB.QLB loaded (provides CALL INTERRUPT for mouse via INT 33h).
' Launch with:   qb /L qb /run ..\WOLFY.BAS
'
'$DYNAMIC
DEFINT A-Z

REM $INCLUDE: 'QBX.BI'

DECLARE SUB BuildTables ()
DECLARE SUB BuildNoise ()
DECLARE SUB LoadMapData ()
DECLARE SUB LoadPcxAtlas ()
DECLARE SUB BuildColormap ()
DECLARE SUB SetPalette ()
DECLARE SUB UpdateEnvironment ()
DECLARE SUB DrawMenu ()
DECLARE SUB FindMenuColors ()
DECLARE SUB DrawMap ()
DECLARE FUNCTION OnOff$ (v AS INTEGER)
DECLARE SUB Render ()
DECLARE SUB BuildColumnTables ()
DECLARE SUB InstallKbHandler ()
DECLARE SUB UninstallKbHandler ()
DECLARE SUB EmsInit ()
DECLARE SUB EmsAlloc (numPages AS INTEGER, handleOut AS INTEGER)
DECLARE SUB EmsMap (handle AS INTEGER, logicalPage AS INTEGER, physicalSlot AS INTEGER)
DECLARE SUB EmsRelease (handle AS INTEGER)
DECLARE FUNCTION Walkable (cell)

CONST PI = 3.14159265#
CONST FINE = 1920
CONST MSZ = 32
CONST TSZ = 128
CONST FP = 128
CONST SW = 320
CONST SH = 200
CONST HSH = 100
CONST NTEX = 18        ' all 18 atlas slots loaded (Skulls restored)
CONST PCXW = 768
CONST PCXH = 1024
' Skybox: full PCX width by 192 rows (full sky 1 from the atlas). Stored 1 byte
' per pixel, row-major in EMS pages of 16 KB. Each row is padded to a 1024-byte
' stride so 16 rows fit per page (12 pages * 16 = 192 rows). Padding avoids the
' page-boundary hopping that would otherwise occur every 21 rows.
CONST SKYW = 768
CONST SKYH = 192
CONST SKYSTRIDE = 1024            ' bytes per padded sky row
CONST NSKYPAGES = 12              ' 192 rows / 16 rows per page

TYPE CAMERA
    x AS INTEGER      ' world position, FP units per cell
    y AS INTEGER
    z AS INTEGER      ' eye height in FP units (0 = floor, FP = ceiling)
    a AS INTEGER      ' yaw, in FINE-step units (0..FINE-1)
    pitch AS INTEGER  ' vertical look, Y-shear in pixels (>0 = up)
END TYPE

DIM SHARED Mp(0 TO MSZ - 1, 0 TO MSZ - 1)
DIM SHARED Sn(0 TO FINE - 1)
DIM SHARED Cs(0 TO FINE - 1)
DIM SHARED ITn(0 TO FINE - 1) AS LONG
DIM SHARED Tn(0 TO FINE - 1) AS LONG
DIM SHARED ColOff(0 TO SW - 1)
DIM SHARED Fc(0 TO SW - 1)
' Textures: 18 atlas slots of 128x128, each in its OWN INT array so it fits
' in a single 64 KB segment. Pixels stored column-major as raw bytes (the INT
' array is just a 16 KB block we PEEK/POKE one byte at a time, byte-offset =
' texX*128 + texY). Direct segment access is much faster than 2D huge-array
' indexing + CLNG unpacking, which was the bottleneck.
DIM SHARED Tex0(0 TO 8191) AS INTEGER:  DIM SHARED Tex1(0 TO 8191) AS INTEGER
DIM SHARED Tex2(0 TO 8191) AS INTEGER:  DIM SHARED Tex3(0 TO 8191) AS INTEGER
DIM SHARED Tex4(0 TO 8191) AS INTEGER:  DIM SHARED Tex5(0 TO 8191) AS INTEGER
DIM SHARED Tex6(0 TO 8191) AS INTEGER:  DIM SHARED Tex7(0 TO 8191) AS INTEGER
DIM SHARED Tex8(0 TO 8191) AS INTEGER:  DIM SHARED Tex9(0 TO 8191) AS INTEGER
DIM SHARED Tex10(0 TO 8191) AS INTEGER: DIM SHARED Tex11(0 TO 8191) AS INTEGER
DIM SHARED Tex12(0 TO 8191) AS INTEGER: DIM SHARED Tex13(0 TO 8191) AS INTEGER
DIM SHARED Tex14(0 TO 8191) AS INTEGER: DIM SHARED Tex15(0 TO 8191) AS INTEGER
DIM SHARED Tex16(0 TO 8191) AS INTEGER: DIM SHARED Tex17(0 TO 8191) AS INTEGER
' Per-slot segment + offset for DEF SEG/PEEK/POKE byte access.
DIM SHARED TexSeg(0 TO NTEX - 1) AS LONG
DIM SHARED TexOff(0 TO NTEX - 1) AS LONG
' Sky 1 and sky 2 both live in EMS. Sky 1 maps into phys slot 3, sky 2 into
' phys slot 2. We pre-fill SkyRow1/SkyRow2 per ceiling-cast row so the main
' col loop only touches conventional memory.
' Per-cell flag: 1 = no ceiling, render skybox; 0 = solid ceiling texture.
DIM SHARED IsSkyCell(0 TO MSZ - 1, 0 TO MSZ - 1) AS INTEGER
' Per-frame sky-column lookup: maps screen col -> sky column index.
DIM SHARED SkyColArr(0 TO SW - 1) AS INTEGER
' Per-row sky-byte caches: filled once per ceiling-cast row from EMS so the
' main col loop only touches conventional memory. SkyRow1 = sky 1 row, SkyRow2
' = sky 2 row. The col loop chooses based on the per-cell sky type (1 or 2).
DIM SHARED SkyRow1(0 TO SW - 1) AS INTEGER
DIM SHARED SkyRow2(0 TO SW - 1) AS INTEGER
'$STATIC
' Per-row scratch + Colormap go in DGROUP for fast near-pointer access in the
' inner render loops (no DEF SEG, no huge-array math).
DIM SHARED RowBuf(0 TO SW - 1) AS INTEGER
DIM SHARED Colormap(0 TO 31, 0 TO 255) AS INTEGER
'$DYNAMIC
' PCX palette, VGA-scaled (0..63 per channel).
DIM SHARED PalR(0 TO 255) AS INTEGER
DIM SHARED PalG(0 TO 255) AS INTEGER
DIM SHARED PalB(0 TO 255) AS INTEGER
DIM SHARED MagentaIdx AS INTEGER        ' transparent texel marker
' Cell-type -> atlas-texture mapping.
'   1..4   full walls
'   5..8   half-walls (walkable from above)
'   9..12  see-through walls
'   13..14 full walls with door art (frame entryways) -- now unused
'   16..19 corner-round diagonals: G=NW, H=NE, I=SE, J=SW (filled half)
'   20..21 sliding doors: K slides west, L slides east
'   22..23 portal endpoints: M = portal A, N = portal B
DIM SHARED WallTex(1 TO 25) AS INTEGER
' Per-cell atlas slot for the wall texture at (x, y). Replaces the implicit
' "cell type -> texture" mapping: cell SHAPE comes from Mp(), TEXTURE from
' MapTex() - so any shape (full, half, diagonal, sliding door, portal) can use
' any of the 18 atlas slots. Parsed from data.cfg [maptex] section.
DIM SHARED MapTex(0 TO MSZ - 1, 0 TO MSZ - 1) AS INTEGER
' Per-cell door state: 0 = closed, FP = fully open, interim = animating.
DIM SHARED DoorOpen(0 TO MSZ - 1, 0 TO MSZ - 1) AS INTEGER
' Track player's last cell so we only fire teleport on the edge of crossing INTO
' a portal, not every frame the camera sits inside one.
DIM SHARED lastCellX AS INTEGER
DIM SHARED lastCellY AS INTEGER
' Portal exit positions discovered at map load: the first walkable cell next
' to any A / B portal cell. Teleport via A drops the player at the B exit.
DIM SHARED portalAx AS INTEGER, portalAy AS INTEGER, portalAdir AS INTEGER
DIM SHARED portalBx AS INTEGER, portalBy AS INTEGER, portalBdir AS INTEGER
DIM SHARED FloorTex AS INTEGER, CeilTex AS INTEGER  ' fallback if map data is absent
' Per-cell floor/ceiling texture slot (parsed from FloorData/CeilingData).
DIM SHARED FloorMap(0 TO MSZ - 1, 0 TO MSZ - 1) AS INTEGER
DIM SHARED CeilMap(0 TO MSZ - 1, 0 TO MSZ - 1) AS INTEGER
DIM SHARED cam AS CAMERA                ' camera state: position, eye height, yaw, pitch
DIM SHARED projD AS INTEGER             ' wall projection distance - taller walls when larger
DIM SHARED halfFov AS SINGLE            ' half-FOV in radians; total FOV = 2*halfFov
DIM SHARED lightBias AS INTEGER         ' added to attenuation; +darker / -brighter
DIM SHARED fogLevel AS INTEGER          ' 0..15; pulls dark end of palette ramps toward grey
DIM SHARED noiseLevel AS INTEGER        ' 0..15; per-pixel brightness perturbation strength
DIM SHARED fogRcur AS INTEGER, fogGcur AS INTEGER, fogBcur AS INTEGER   ' current fog tint (VGA 0..63)
' Per-cell environment type. Drives gradual transitions of lightBias / fogLevel /
' fog tint / noiseLevel as the player enters and leaves rooms.
DIM SHARED EnvMap(0 TO MSZ - 1, 0 TO MSZ - 1) AS INTEGER
DIM SHARED tgtLight AS INTEGER, tgtFog AS INTEGER, tgtNoise AS INTEGER
DIM SHARED tgtFogR AS INTEGER, tgtFogG AS INTEGER, tgtFogB AS INTEGER
' ESC-menu options. All default ON. Tweaked via the in-game menu (ESC).
DIM SHARED menuOpen AS INTEGER, menuSel AS INTEGER
DIM SHARED optMouseY AS INTEGER          ' 0 = mouse Y look disabled
DIM SHARED optBob AS INTEGER             ' 0 = head bob disabled
DIM SHARED optEffects AS INTEGER         ' 0 = environment FX forced off (clear room)
DIM SHARED optVsync AS INTEGER           ' 0 = skip WAIT &H3DA, 8 before PUT
DIM SHARED textFg AS INTEGER, textBg AS INTEGER  ' palette indices chosen for menu text
' EMS (LIM 3.2+) state. Sky and (in stage 2) textures live in expanded memory,
' freed from conventional memory. pageFrameSeg is the 64 KB window the EMS
' driver provides for accessing pages; physical slots 0..3 (slot N at offset
' N*&H4000) within that window each hold one 16 KB logical page.
DIM SHARED emsAvailable AS INTEGER
DIM SHARED pageFrameSeg AS INTEGER
DIM SHARED skyHandle AS INTEGER, sky2Handle AS INTEGER, texHandle AS INTEGER
DIM SHARED prevSkyPage AS INTEGER     ' last logical sky 1 page mapped to slot 3
DIM SHARED prevSky2Page AS INTEGER    ' last logical sky 2 page mapped to slot 2
DIM SHARED mapMode AS INTEGER                    ' 0 = FPS view, -1 = top-down map
DIM SHARED kTabPrev AS INTEGER                   ' edge-trigger state for Tab
DIM SHARED Noise(0 TO 8191) AS INTEGER  ' precomputed signed noise table
DIM SHARED noisePos AS LONG             ' rolling index into Noise(); animates between frames
DIM SHARED bobPhase AS INTEGER          ' walking head-bob phase (FINE units)
DIM SHARED bobAmp AS INTEGER            ' bob amplitude in screen pixels (0 when still)

' Per-column hit buffer for multi-hit raycast (half-walls + back wall).
' Unified DDA fills it in ascending distance order - no separate H/V lists.
DIM SHARED hDist(0 TO 31) AS LONG
DIM SHARED hCell(0 TO 31)
DIM SHARED hTexCol(0 TO 31)
DIM SHARED hTexSlot(0 TO 31)            ' atlas slot resolved at hit time
DIM SHARED hitIsHoriz(0 TO 31)
DIM SHARED hLight(0 TO 31)              ' light level (0-15) of the cell hit
DIM SHARED hFlicker(0 TO 31)            ' 1 if cell flickers, 0 otherwise

' Light map: per-cell brightness + flicker flag, parsed from LightData.
DIM SHARED LMp(0 TO MSZ - 1, 0 TO MSZ - 1)
DIM SHARED Flk(0 TO MSZ - 1, 0 TO MSZ - 1)
DIM SHARED flickerAmt AS INTEGER        ' per-frame flicker offset, applied to flickering cells

' GET/PUT back-buffer (in conventional memory). The 64 KB cost is paid for by
' halving the sky array and dropping the Skulls texture (slot 17) elsewhere.
DIM SHARED ScrBuf(0 TO 32001)
DIM SHARED BufSeg AS LONG
DIM SHARED BufPix AS LONG
DIM SHARED CeilWord
DIM SHARED FloorWord
DIM SHARED InR AS RegType
DIM SHARED OutR AS RegType
DIM SHARED InRX AS RegTypeX
DIM SHARED OutRX AS RegTypeX

' Custom INT 9 handler: 29 bytes of machine code + 256-byte keystate, all in
' one STATIC array so the segment is stable and we can use CS-relative addressing.
' Layout (byte offset from VARPTR(IsrBuf(0))):
'   0..28   ISR code
'   64..319 keystate[scanCode] = 1 (down) / 0 (up)
'$STATIC
DIM SHARED IsrBuf(0 TO 159) AS INTEGER
'$DYNAMIC
DIM SHARED KsSeg AS LONG
DIM SHARED KsBase AS LONG
DIM SHARED OldIsr9Seg AS INTEGER
DIM SHARED OldIsr9Off AS INTEGER

RANDOMIZE TIMER

' Capture each texture array's segment + offset BEFORE LoadPcxAtlas runs, so
' the loader can POKE bytes directly into the right segment.
TexSeg(0) = VARSEG(Tex0(0)) AND 65535&:   TexOff(0) = VARPTR(Tex0(0)) AND 65535&
TexSeg(1) = VARSEG(Tex1(0)) AND 65535&:   TexOff(1) = VARPTR(Tex1(0)) AND 65535&
TexSeg(2) = VARSEG(Tex2(0)) AND 65535&:   TexOff(2) = VARPTR(Tex2(0)) AND 65535&
TexSeg(3) = VARSEG(Tex3(0)) AND 65535&:   TexOff(3) = VARPTR(Tex3(0)) AND 65535&
TexSeg(4) = VARSEG(Tex4(0)) AND 65535&:   TexOff(4) = VARPTR(Tex4(0)) AND 65535&
TexSeg(5) = VARSEG(Tex5(0)) AND 65535&:   TexOff(5) = VARPTR(Tex5(0)) AND 65535&
TexSeg(6) = VARSEG(Tex6(0)) AND 65535&:   TexOff(6) = VARPTR(Tex6(0)) AND 65535&
TexSeg(7) = VARSEG(Tex7(0)) AND 65535&:   TexOff(7) = VARPTR(Tex7(0)) AND 65535&
TexSeg(8) = VARSEG(Tex8(0)) AND 65535&:   TexOff(8) = VARPTR(Tex8(0)) AND 65535&
TexSeg(9) = VARSEG(Tex9(0)) AND 65535&:   TexOff(9) = VARPTR(Tex9(0)) AND 65535&
TexSeg(10) = VARSEG(Tex10(0)) AND 65535&: TexOff(10) = VARPTR(Tex10(0)) AND 65535&
TexSeg(11) = VARSEG(Tex11(0)) AND 65535&: TexOff(11) = VARPTR(Tex11(0)) AND 65535&
TexSeg(12) = VARSEG(Tex12(0)) AND 65535&: TexOff(12) = VARPTR(Tex12(0)) AND 65535&
TexSeg(13) = VARSEG(Tex13(0)) AND 65535&: TexOff(13) = VARPTR(Tex13(0)) AND 65535&
TexSeg(14) = VARSEG(Tex14(0)) AND 65535&: TexOff(14) = VARPTR(Tex14(0)) AND 65535&
TexSeg(15) = VARSEG(Tex15(0)) AND 65535&: TexOff(15) = VARPTR(Tex15(0)) AND 65535&
TexSeg(16) = VARSEG(Tex16(0)) AND 65535&: TexOff(16) = VARPTR(Tex16(0)) AND 65535&
TexSeg(17) = VARSEG(Tex17(0)) AND 65535&: TexOff(17) = VARPTR(Tex17(0)) AND 65535&

PRINT "Initialising EMS..."
CALL EmsInit
IF NOT emsAvailable THEN
  PRINT "ERROR: EMS not available. WOLFY needs EMM386 / NTVDM EMS to run."
  END
END IF
CALL EmsAlloc(NSKYPAGES, skyHandle)
IF skyHandle < 0 THEN PRINT "ERROR: EMS sky 1 alloc failed.": END
CALL EmsAlloc(NSKYPAGES, sky2Handle)
IF sky2Handle < 0 THEN PRINT "ERROR: EMS sky 2 alloc failed.": END
PRINT "Loading data.cfg..."
CALL LoadMapData
' Scan for portal A/B endpoints. For each portal cell, the FIRST walkable
' (cell type 00) neighbour found in N/E/S/W order becomes that portal's exit
' position; the direction toward that neighbour becomes the facing.
portalAx = -1: portalAy = -1: portalAdir = 0
portalBx = -1: portalBy = -1: portalBdir = 0
FOR psy = 0 TO MSZ - 1
  FOR psx = 0 TO MSZ - 1
    pcv = Mp(psx, psy)
    IF (pcv = &HA AND portalAx < 0) OR (pcv = &HB AND portalBx < 0) THEN
      FOR dirIdx = 0 TO 3
        SELECT CASE dirIdx
          CASE 0: ddx = 0:  ddy = -1     ' north
          CASE 1: ddx = 1:  ddy = 0      ' east
          CASE 2: ddx = 0:  ddy = 1      ' south
          CASE 3: ddx = -1: ddy = 0      ' west
        END SELECT
        nnx = psx + ddx: nny = psy + ddy
        IF nnx >= 0 AND nnx < MSZ AND nny >= 0 AND nny < MSZ THEN
          IF Mp(nnx, nny) = 0 AND portalAx < 0 AND pcv = &HA THEN
            portalAx = nnx: portalAy = nny: portalAdir = dirIdx
            EXIT FOR
          END IF
          IF Mp(nnx, nny) = 0 AND portalBx < 0 AND pcv = &HB THEN
            portalBx = nnx: portalBy = nny: portalBdir = dirIdx
            EXIT FOR
          END IF
        END IF
      NEXT dirIdx
    END IF
  NEXT psx
NEXT psy
PRINT "Loading tmap.pcx..."
CALL LoadPcxAtlas
PRINT "Building colormap..."
CALL BuildColormap
SCREEN 13
CALL BuildTables
CALL BuildNoise
CALL SetPalette

' Slot index == atlas index. The atlas has 18 images at PCX-rows 0..383:
'   0 Wall Simple      6 Wall Wood       12 Wall Transparent
'   1 Wall Mossy       7 Wall Cherub 1   13 Ceiling 1
'   2 Wall ExMossy 1   8 Wall Cherub 2   14 Ceiling 2
'   3 Wall ExMossy 2   9 Floor Cobbles   15 Door 1
'   4 Wall Gargoyle 1 10 Floor Rust      16 Door 2
'   5 Wall Gargoyle 2 11 Floor Grass     17 Wall Skulls
' Cells: 1..4 full walls, 5..8 half-walls, 9..12 see-through, 13..14 door walls.
WallTex(1) = 0:   WallTex(2) = 6:   WallTex(3) = 1:   WallTex(4) = 17
WallTex(5) = 2:   WallTex(6) = 3:   WallTex(7) = 4:   WallTex(8) = 5
WallTex(9) = 12:  WallTex(10) = 12: WallTex(11) = 7:  WallTex(12) = 8
WallTex(13) = 15: WallTex(14) = 16
WallTex(16) = 0:  WallTex(17) = 0:  WallTex(18) = 0:  WallTex(19) = 0
WallTex(20) = 15: WallTex(21) = 15    ' KL pair: both halves use Door 1
WallTex(22) = 12: WallTex(23) = 12    ' portals: see-through archway texture
WallTex(24) = 16: WallTex(25) = 16    ' OP pair: both halves use Door 2
lastCellX = -1: lastCellY = -1
FloorTex = 9      ' fallback (per-cell FloorMap overrides this)
CeilTex = 13      ' fallback

' Sky cells are loaded from data.cfg [sky] section (0 = no sky, 1 = sky 1, 2 = sky 2).

' Set GET/PUT header (width-in-bits, height) and cache seg+offset for direct POKE.
ScrBuf(0) = 2560                    ' width in bits (320 * 8)
ScrBuf(1) = 200                     ' height
BufSeg = VARSEG(ScrBuf(0)) AND 65535&
BufPix = (VARPTR(ScrBuf(0)) AND 65535&) + 4

' Pre-pack ceiling/floor fill words for the two rows the floorcast doesn't reach
' (row 0 and the horizon). Far-distance values in the stone ramp = mostly black.
CeilWord = 0
FloorWord = 0

cam.x = 16 * FP + FP \ 2
cam.y = 16 * FP + FP \ 2
cam.z = FP \ 2
cam.a = 240
cam.pitch = 0
projD = 277
halfFov = PI / 6
lightBias = 0       ' driven per-frame by UpdateEnvironment (range -40..+40)
fogLevel = 0
noiseLevel = 0
fogRcur = 28: fogGcur = 28: fogBcur = 32   ' neutral grey starting tint
tgtLight = 0: tgtFog = 0: tgtNoise = 0
tgtFogR = 28: tgtFogG = 28: tgtFogB = 32
menuOpen = 0: menuSel = 0
optMouseY = -1: optBob = -1: optEffects = -1: optVsync = -1
CALL FindMenuColors
CALL BuildColumnTables                  ' column tables depend on halfFov

' Initialize mouse driver (INT 33h fn 00h)
InR.ax = 0
CALL INTERRUPT(&H33, InR, OutR)
mouseOK = (OutR.ax <> 0)
IF mouseOK THEN
  InR.ax = 2                        ' fn 02h: hide cursor
  CALL INTERRUPT(&H33, InR, OutR)
  InR.ax = 11                       ' fn 0Bh: zero out motion counters
  CALL INTERRUPT(&H33, InR, OutR)
END IF

CALL InstallKbHandler

dirty = -1

DO
  ' Flicker drives torch cells; new random offset every frame, and forcing
  ' dirty keeps the lighting alive even when the player stands still.
  flickerAmt = INT(RND * 7) - 3
  dirty = -1

  IF dirty THEN
    IF mapMode THEN
      CALL DrawMap
    ELSE
      CALL Render
    END IF
    IF optVsync THEN WAIT &H3DA, 8   ' vsync, then blit
    PUT (0, 0), ScrBuf, PSET
    ' Player arrow overlay (drawn on top of the just-blitted frame in A000).
    ' The map itself rotates around the player, so the arrow is fixed pointing up.
    IF mapMode THEN
      LINE (160, 90)-(154, 110), textFg
      LINE (160, 90)-(166, 110), textFg
      LINE (154, 110)-(166, 110), textFg
    END IF
    dirty = 0
  END IF

  IF menuOpen THEN CALL DrawMenu

  ' Poll scancode table populated by our INT 9 handler. Multiple keys may be
  ' down simultaneously, and release is reported the moment IRQ1 fires.
  DEF SEG = KsSeg
  kEscNow = PEEK(KsBase + 1)
  kTabNow = PEEK(KsBase + &H0F)       ' Tab: toggle map view
  IF menuOpen THEN
    kMU = PEEK(KsBase + &H48)         ' menu nav: arrow up
    kMD = PEEK(KsBase + &H50)         ' menu nav: arrow down
    kMEnter = PEEK(KsBase + &H1C)     ' Enter: toggle / select
  END IF
  DEF SEG

  ' ESC (edge-triggered) toggles the menu.
  IF kEscNow AND NOT kEscPrev THEN
    menuOpen = NOT menuOpen
    IF menuOpen THEN
      menuSel = 0
      vF = 0: vS = 0                  ' stop any momentum when entering menu
    END IF
    dirty = -1
  END IF
  kEscPrev = kEscNow

  ' Tab (edge-triggered, ignored when menu is open) toggles between map and FPS view.
  IF kTabNow AND NOT kTabPrev AND NOT menuOpen THEN
    mapMode = NOT mapMode
    dirty = -1
  END IF
  kTabPrev = kTabNow

  ' --- Menu mode: ignore all game input, handle nav + select instead. -------
  IF menuOpen THEN
    IF kMU AND NOT kMUprev THEN
      menuSel = menuSel - 1
      IF menuSel < 0 THEN menuSel = 4
      dirty = -1
    END IF
    IF kMD AND NOT kMDprev THEN
      menuSel = menuSel + 1
      IF menuSel > 4 THEN menuSel = 0
      dirty = -1
    END IF
    kMUprev = kMU: kMDprev = kMD

    IF kMEnter AND NOT kMEnterPrev THEN
      SELECT CASE menuSel
        CASE 0: optMouseY = NOT optMouseY
        CASE 1: optBob = NOT optBob
        CASE 2: optEffects = NOT optEffects
        CASE 3: optVsync = NOT optVsync
        CASE 4: EXIT DO                ' exit the game
      END SELECT
      dirty = -1
    END IF
    kMEnterPrev = kMEnter

    ' Drain mouse motion so opening the menu doesn't accumulate a pending swing.
    IF mouseOK THEN
      InR.ax = 11
      CALL INTERRUPT(&H33, InR, OutR)
    END IF
    GOTO loopEnd
  END IF
  ' Reset edge-trackers so the first press after closing the menu doesn't fire.
  kMUprev = 0: kMDprev = 0: kMEnterPrev = 0

  DEF SEG = KsSeg
  mvF = 0: mvS = 0
  IF PEEK(KsBase + &H11) THEN mvF = mvF + 1          ' W
  IF PEEK(KsBase + &H1F) THEN mvF = mvF - 1          ' S
  IF PEEK(KsBase + &H1E) THEN mvS = mvS - 1          ' A
  IF PEEK(KsBase + &H20) THEN mvS = mvS + 1          ' D
  kUp = PEEK(KsBase + &H48)
  kDn = PEEK(KsBase + &H50)
  kLt = PEEK(KsBase + &H4B)
  kRt = PEEK(KsBase + &H4D)
  kR = PEEK(KsBase + &H13)             ' R: random teleport
  kE = PEEK(KsBase + &H12)             ' E: open nearby door
  kShift = PEEK(KsBase + &H2A) OR PEEK(KsBase + &H36)  ' Shift: duck
  kSpace = PEEK(KsBase + &H39)         ' Space: fly up
  DEF SEG

  ' Doom-style accel/decel. vF/vS are velocities scaled by 256;
  ' position delta = v * trig / 8192 so peak (v=256) matches the old fixed speed.
  IF mvF <> 0 THEN
    vF = vF + mvF * 32
    IF vF > 256 THEN vF = 256
    IF vF < -256 THEN vF = -256
  ELSE
    vF = CLNG(vF) * 220 \ 256
    IF ABS(vF) < 4 THEN vF = 0
  END IF
  IF mvS <> 0 THEN
    vS = vS + mvS * 32
    IF vS > 256 THEN vS = 256
    IF vS < -256 THEN vS = -256
  ELSE
    vS = CLNG(vS) * 220 \ 256
    IF ABS(vS) < 4 THEN vS = 0
  END IF

  ' Head-bob: advance the phase proportional to current speed, scale the
  ' amplitude with speed too so a still camera doesn't bob.
  speedMag = ABS(vF) + ABS(vS)
  IF speedMag > 256 THEN speedMag = 256
  IF optBob THEN
    bobPhase = bobPhase + (speedMag \ 4)
    DO WHILE bobPhase >= FINE: bobPhase = bobPhase - FINE: LOOP
    bobAmp = speedMag \ 32                      ' 0 at rest, max ~8 px at full speed
  ELSE
    bobPhase = 0: bobAmp = 0
  END IF
  IF speedMag > 0 THEN dirty = -1

  IF vF OR vS THEN
    nx& = cam.x + (CLNG(vF) * Cs(cam.a) - CLNG(vS) * Sn(cam.a)) \ 4096
    ny& = cam.y + (CLNG(vF) * Sn(cam.a) + CLNG(vS) * Cs(cam.a)) \ 4096
    okX = 0
    okY = 0
    mxN = nx& \ FP: myCur = cam.y \ FP
    cellNX = Mp(mxN, myCur)
    IF cellNX = 0 OR cellNX = &HA OR cellNX = &HB THEN
      okX = -1
    ELSEIF cellNX = 2 AND cam.z >= FP \ 2 + 4 THEN
      okX = -1
    ELSEIF cellNX >= 4 AND cellNX <= 7 THEN
      uN = nx& - mxN * FP: vN = cam.y - myCur * FP
      SELECT CASE cellNX
        CASE 4: IF uN + vN >= FP THEN okX = -1
        CASE 5: IF uN <= vN THEN okX = -1
        CASE 6: IF uN + vN <= FP THEN okX = -1
        CASE 7: IF uN >= vN THEN okX = -1
      END SELECT
    ELSEIF cellNX = 8 OR cellNX = 9 THEN
      IF DoorOpen(mxN, myCur) >= FP THEN okX = -1
    END IF
    IF okX THEN cam.x = nx&: dirty = -1

    mxCur = cam.x \ FP: myN = ny& \ FP
    cellNY = Mp(mxCur, myN)
    IF cellNY = 0 OR cellNY = &HA OR cellNY = &HB THEN
      okY = -1
    ELSEIF cellNY = 2 AND cam.z >= FP \ 2 + 4 THEN
      okY = -1
    ELSEIF cellNY >= 4 AND cellNY <= 7 THEN
      uN = cam.x - mxCur * FP: vN = ny& - myN * FP
      SELECT CASE cellNY
        CASE 4: IF uN + vN >= FP THEN okY = -1
        CASE 5: IF uN <= vN THEN okY = -1
        CASE 6: IF uN + vN <= FP THEN okY = -1
        CASE 7: IF uN >= vN THEN okY = -1
      END SELECT
    ELSEIF cellNY = 8 OR cellNY = 9 THEN
      IF DoorOpen(mxCur, myN) >= FP THEN okY = -1
    END IF
    IF okY THEN cam.y = ny&: dirty = -1

    ' Portal teleport: if we just crossed INTO a portal cell, transform
    ' position+heading to the matching cell in the other portal.
    nowCx = cam.x \ FP: nowCy = cam.y \ FP
    nowCell = Mp(nowCx, nowCy)
    IF (nowCx <> lastCellX OR nowCy <> lastCellY) THEN
      ' Generic portal teleport: drop player on the partner portal's exit cell,
      ' facing the direction that cell sits relative to its portal source.
      tpExit = 0
      IF nowCell = &HA AND portalBx >= 0 THEN
        cam.x = portalBx * FP + FP \ 2
        cam.y = portalBy * FP + FP \ 2
        tpDir = portalBdir
        tpExit = -1
      ELSEIF nowCell = &HB AND portalAx >= 0 THEN
        cam.x = portalAx * FP + FP \ 2
        cam.y = portalAy * FP + FP \ 2
        tpDir = portalAdir
        tpExit = -1
      END IF
      IF tpExit THEN
        SELECT CASE tpDir
          CASE 0: cam.a = 3 * FINE \ 4         ' exit cell to the north -> face north
          CASE 1: cam.a = 0                    ' east
          CASE 2: cam.a = FINE \ 4             ' south
          CASE 3: cam.a = FINE \ 2             ' west
        END SELECT
        dirty = -1
      END IF
    END IF
    lastCellX = cam.x \ FP
    lastCellY = cam.y \ FP
  END IF

  ' UP/DOWN: wall projection distance (taller / shorter walls).
  ' LEFT/RIGHT: half-FOV. Rebuilds column tables only while the key is held.
  IF kUp THEN
    projD = projD + 5
    IF projD > 800 THEN projD = 800
    dirty = -1
  END IF
  IF kDn THEN
    projD = projD - 5
    IF projD < 50 THEN projD = 50
    dirty = -1
  END IF
  IF kLt THEN
    halfFov = halfFov - .02
    IF halfFov < PI / 12 THEN halfFov = PI / 12
    CALL BuildColumnTables
    dirty = -1
  END IF
  IF kRt THEN
    halfFov = halfFov + .02
    IF halfFov > PI / 3 THEN halfFov = PI / 3
    CALL BuildColumnTables
    dirty = -1
  END IF

  ' Environment map: ease light / fog / tint / noise toward the player-cell target.
  CALL UpdateEnvironment

  ' Shift = duck, Space = fly; else return smoothly to standing height. If
  ' standing on a half-wall (cell at cam x/y is 5-8 and we entered from above),
  ' the "ground" is raised to FP/2 and the standing eye is near the ceiling.
  camCellNow = Mp(cam.x \ FP, cam.y \ FP)
  IF camCellNow = 2 THEN
    zTarget = FP - 16                    ' standing on top of a half-wall
  ELSE
    zTarget = FP \ 2                     ' standing on floor (default)
  END IF
  IF kShift AND NOT kSpace THEN
    IF camCellNow = 2 THEN
      zTarget = FP \ 2 + 6               ' duck while on half-wall (just above its top)
    ELSE
      zTarget = 6                        ' duck on floor
    END IF
  END IF
  IF kSpace AND NOT kShift THEN zTarget = FP - 6
  IF cam.z < zTarget THEN
    cam.z = cam.z + 3
    IF cam.z > zTarget THEN cam.z = zTarget
    dirty = -1
  ELSEIF cam.z > zTarget THEN
    cam.z = cam.z - 3
    IF cam.z < zTarget THEN cam.z = zTarget
    dirty = -1
  END IF

  ' E (edge-triggered): start opening any adjacent door cell.
  IF kE AND NOT kEprev THEN
    pmx = cam.x \ FP: pmy = cam.y \ FP
    FOR doorDy = -1 TO 1
      FOR doorDx = -1 TO 1
        dcx = pmx + doorDx: dcy = pmy + doorDy
        IF dcx >= 0 AND dcx < MSZ AND dcy >= 0 AND dcy < MSZ THEN
          dCell = Mp(dcx, dcy)
          IF (dCell = 8 OR dCell = 9) AND DoorOpen(dcx, dcy) = 0 THEN
            DoorOpen(dcx, dcy) = 1     ' kick off animation
          END IF
        END IF
      NEXT doorDx
    NEXT doorDy
  END IF
  kEprev = kE

  ' Advance animating doors (any with 0 < DoorOpen < FP).
  FOR doorY = 0 TO MSZ - 1
    FOR doorX = 0 TO MSZ - 1
      IF DoorOpen(doorX, doorY) > 0 AND DoorOpen(doorX, doorY) < FP THEN
        DoorOpen(doorX, doorY) = DoorOpen(doorX, doorY) + 4
        IF DoorOpen(doorX, doorY) > FP THEN DoorOpen(doorX, doorY) = FP
        dirty = -1
      END IF
    NEXT doorX
  NEXT doorY

  ' R (edge-triggered): teleport to a random walkable cell, facing a random direction.
  IF kR AND NOT kRprev THEN
    DO
      rxc = INT(RND * MSZ)
      ryc = INT(RND * MSZ)
    LOOP UNTIL Mp(rxc, ryc) = 0          ' only land in fully-empty cells
    cam.x = rxc * FP + FP \ 2
    cam.y = ryc * FP + FP \ 2
    cam.a = INT(RND * FINE)
    cam.pitch = INT(RND * 161) - 80
    vF = 0: vS = 0
    dirty = -1
  END IF
  kRprev = kR

  IF mouseOK THEN
    InR.ax = 11                                      ' fn 0Bh: read motion deltas
    CALL INTERRUPT(&H33, InR, OutR)
    mdx = OutR.cx
    mdy = OutR.dx
    IF mdx <> 0 THEN
      cam.a = cam.a + mdx \ 2
      DO WHILE cam.a < 0: cam.a = cam.a + FINE: LOOP
      DO WHILE cam.a >= FINE: cam.a = cam.a - FINE: LOOP
      dirty = -1
    END IF
    ' Mickeys are positive when mouse moves down; subtract so mouse-up = look up.
    IF mdy <> 0 AND optMouseY THEN
      cam.pitch = cam.pitch - mdy \ 2
      IF cam.pitch > 80 THEN cam.pitch = 80
      IF cam.pitch < -80 THEN cam.pitch = -80
      dirty = -1
    END IF
  END IF
loopEnd:
LOOP

IF mouseOK THEN
  InR.ax = 1
  CALL INTERRUPT(&H33, InR, OutR)
END IF
CALL UninstallKbHandler
IF skyHandle >= 0 THEN CALL EmsRelease(skyHandle)
IF sky2Handle >= 0 THEN CALL EmsRelease(sky2Handle)
SCREEN 0
WIDTH 80, 25
PRINT "Done."
END


SUB LoadMapData
  ' Read data.cfg and populate Mp / LMp / Flk / FloorMap / CeilMap / EnvMap.
  ' Format: '#' starts a comment line; blank lines skipped; sections are
  ' [name] headers followed by 32 CSV-integer rows of 32 cells each.
  ' Light values >= 100 mean "flickering with base (value - 100)".
  curSection$ = ""
  curRow = 0
  OPEN "data.cfg" FOR INPUT AS #1
  DO WHILE NOT EOF(1)
    LINE INPUT #1, lineRaw$
    line$ = LTRIM$(RTRIM$(lineRaw$))
    IF LEN(line$) > 0 AND LEFT$(line$, 1) <> "#" THEN
      IF LEFT$(line$, 1) = "[" THEN
        endP = INSTR(line$, "]")
        IF endP > 2 THEN
          curSection$ = MID$(line$, 2, endP - 2)
          curRow = 0
        END IF
      ELSEIF curRow < MSZ THEN
        ' Walk the row, splitting on commas. Each token = one integer cell.
        ' (Note: variable `posn` instead of `pos` because POS is reserved.)
        posn = 1
        col = 0
        DO WHILE col < MSZ AND posn <= LEN(line$)
          commaP = INSTR(posn, line$, ",")
          IF commaP = 0 THEN
            tokLen = LEN(line$) - posn + 1
          ELSE
            tokLen = commaP - posn
          END IF
          token$ = LTRIM$(RTRIM$(MID$(line$, posn, tokLen)))
          v = VAL("&H" + token$)         ' tokens are 2-char hex (00..FF)
          SELECT CASE curSection$
            CASE "map"
              Mp(col, curRow) = v
            CASE "light"
              ' High bit = flicker; low nibble = base brightness (0..F).
              IF (v AND &H80) THEN
                LMp(col, curRow) = v AND &H0F
                Flk(col, curRow) = -1
              ELSE
                LMp(col, curRow) = v AND &H0F
                Flk(col, curRow) = 0
              END IF
            CASE "floor"
              FloorMap(col, curRow) = v
            CASE "ceiling"
              CeilMap(col, curRow) = v
            CASE "env"
              EnvMap(col, curRow) = v
            CASE "sky"
              IsSkyCell(col, curRow) = v
            CASE "maptex"
              MapTex(col, curRow) = v
          END SELECT
          col = col + 1
          IF commaP = 0 THEN
            EXIT DO
          ELSE
            posn = commaP + 1
          END IF
        LOOP
        curRow = curRow + 1
      END IF
    END IF
  LOOP
  CLOSE #1
END SUB


FUNCTION Walkable (cell)
  ' Empty (0) or half-wall (5-8) is passable; full walls (1-4) and
  ' see-through full walls (9-C) block movement.
  Walkable = (cell = 0) OR (cell = 2)
END FUNCTION

SUB InstallKbHandler
  ' Write the ISR machine code into IsrBuf, then hook INT 9.
  ' MOV CS:[BX + ksOff], AL uses absolute disp16 from CS:0, so we patch the
  ' keystate offset (= VARPTR(IsrBuf(0)) + 64) into the instruction.
  ksOff& = (VARPTR(IsrBuf(0)) AND 65535&) + 64&

  DEF SEG = VARSEG(IsrBuf(0))
  isrAt = VARPTR(IsrBuf(0))
  POKE isrAt + 0, &H50               ' PUSH AX
  POKE isrAt + 1, &H53               ' PUSH BX
  POKE isrAt + 2, &HE4               ' IN AL, 60h
  POKE isrAt + 3, &H60
  POKE isrAt + 4, &H88               ' MOV BL, AL
  POKE isrAt + 5, &HC3
  POKE isrAt + 6, &H80               ' AND BL, 7Fh
  POKE isrAt + 7, &HE3
  POKE isrAt + 8, &H7F
  POKE isrAt + 9, &H30               ' XOR BH, BH
  POKE isrAt + 10, &HFF
  POKE isrAt + 11, &HD0              ' ROL AL, 1   (bit 7 -> bit 0)
  POKE isrAt + 12, &HC0
  POKE isrAt + 13, &H24              ' AND AL, 1
  POKE isrAt + 14, &H01
  POKE isrAt + 15, &H34              ' XOR AL, 1   AL = 1 if press, 0 if release
  POKE isrAt + 16, &H01
  POKE isrAt + 17, &H2E              ' CS: segment override
  POKE isrAt + 18, &H88              ' MOV r/m8, r8
  POKE isrAt + 19, &H87              ' ModRM: [BX + disp16], AL
  POKE isrAt + 20, ksOff& AND 255
  POKE isrAt + 21, (ksOff& \ 256) AND 255
  POKE isrAt + 22, &HB0              ' MOV AL, 20h
  POKE isrAt + 23, &H20
  POKE isrAt + 24, &HE6              ' OUT 20h, AL  (PIC EOI)
  POKE isrAt + 25, &H20
  POKE isrAt + 26, &H5B              ' POP BX
  POKE isrAt + 27, &H58              ' POP AX
  POKE isrAt + 28, &HCF              ' IRET

  ' Clear 256-byte keystate.
  FOR i = 64 TO 319: POKE isrAt + i, 0: NEXT i
  DEF SEG

  ' Save old INT 9 vector (DOS 35h).
  InRX.ax = &H3509
  CALL INTERRUPTX(&H21, InRX, OutRX)
  OldIsr9Seg = OutRX.es
  OldIsr9Off = OutRX.bx

  ' Install ours (DOS 25h).
  InRX.ax = &H2509
  InRX.ds = VARSEG(IsrBuf(0))
  InRX.dx = VARPTR(IsrBuf(0))
  CALL INTERRUPTX(&H21, InRX, OutRX)

  KsSeg = VARSEG(IsrBuf(0)) AND 65535&
  KsBase = (VARPTR(IsrBuf(0)) AND 65535&) + 64&
END SUB

SUB UninstallKbHandler
  ' Critical: leaving our ISR installed after exit would break all keyboard
  ' input in DOSBox until restart.
  InRX.ax = &H2509
  InRX.ds = OldIsr9Seg
  InRX.dx = OldIsr9Off
  CALL INTERRUPTX(&H21, InRX, OutRX)
END SUB

SUB BuildTables
  FOR a = 0 TO FINE - 1
    r! = a * 2 * PI / FINE
    Sn(a) = INT(SIN(r!) * 256 + .5)
    Cs(a) = INT(COS(r!) * 256 + .5)
    IF ABS(SIN(r!)) < .0001 THEN
      ITn(a) = 256000&: Tn(a) = 0
    ELSEIF ABS(COS(r!)) < .0001 THEN
      ITn(a) = 0: Tn(a) = 256000&
    ELSE
      ITn(a) = CLNG(COS(r!) / SIN(r!) * 256)
      Tn(a) = CLNG(SIN(r!) / COS(r!) * 256)
    END IF
  NEXT a

END SUB

SUB BuildColumnTables
  ' Recomputed whenever halfFov changes (LEFT/RIGHT arrows). 320 ATN/COS calls
  ' is non-trivial in QB, but only runs while an arrow is held.
  FOR c = 0 TO SW - 1
    d! = (c - 160 + .5) / 160 * TAN(halfFov)
    rad! = ATN(d!)
    ColOff(c) = INT(rad! / (2 * PI) * FINE + .5)
    IF ColOff(c) < 0 THEN ColOff(c) = ColOff(c) + FINE
    Fc(c) = INT(COS(rad!) * 256 + .5)
  NEXT c
END SUB

SUB BuildNoise
  ' Signed-byte-ish noise in range [-15..+15], 8192 entries.
  ' Sampled per-pixel during Render when noiseLevel > 0; the AND-8191 wrap
  ' makes this a power-of-two ring with cheap indexing.
  FOR i = 0 TO 8191
    Noise(i) = INT(RND * 31) - 15
  NEXT i
END SUB

SUB LoadPcxAtlas
  ' Load tmap.pcx (768 x 1024, 8 bpp, RLE) into Tex() + PalR/G/B.
  ' Top 384 rows: 18 textures of 128x128 (6 across, 3 down).
  ' Rows 384..1023: two 768x320 skyboxes - not yet loaded.
  DIM pcxF AS INTEGER
  DIM fileSize AS LONG
  DIM scan(0 TO 767) AS INTEGER

  pcxF = FREEFILE
  OPEN "tmap.pcx" FOR BINARY AS #pcxF
  fileSize = LOF(pcxF)

  ' Skip 128-byte header. (We trust the file shape per CONSTs above.)
  hdr$ = INPUT$(128, #pcxF)
  IF ASC(LEFT$(hdr$, 1)) <> 10 THEN
    CLOSE #pcxF
    PRINT "tmap.pcx: bad PCX header"
    END
  END IF

  ' RLE-decode every scanline. Scanlines run sequentially; no boundary marker
  ' between them, so we just count BytesPerLine pixels per row.
  FOR yy = 0 TO PCXH - 1
    bytesDecoded = 0
    DO WHILE bytesDecoded < PCXW
      bv = ASC(INPUT$(1, #pcxF))
      IF (bv AND &HC0) = &HC0 THEN
        runCount = bv AND &H3F
        vv = ASC(INPUT$(1, #pcxF))
        FOR ri = 1 TO runCount
          IF bytesDecoded < PCXW THEN
            scan(bytesDecoded) = vv
            bytesDecoded = bytesDecoded + 1
          END IF
        NEXT ri
      ELSE
        scan(bytesDecoded) = bv
        bytesDecoded = bytesDecoded + 1
      END IF
    LOOP

    ' Distribute scanline pixels to texture slots (top 384 rows only).
    ' Tex storage is column-major (texX*128 + texY) with 2 pixels packed per
    ' INTEGER. Even Y -> low byte, odd Y -> high byte. We OR-merge so the
    ' partner byte (set on a different scanline pass) survives.
    IF yy < 384 THEN
      texRow = yy \ 128
      yInTex = yy AND 127
      FOR xx = 0 TO PCXW - 1
        texCol = xx \ 128
        xInTex = xx AND 127
        slot = texRow * 6 + texCol           ' slot == atlas index
        IF slot < NTEX THEN                  ' skip dropped Skulls slot (17)
          byteOff = xInTex * 128 + yInTex    ' column-major byte layout
          DEF SEG = TexSeg(slot)
          POKE TexOff(slot) + byteOff, scan(xx)
        END IF
      NEXT xx
      DEF SEG
    ELSEIF yy >= 384 AND yy < 384 + SKYH THEN
      ' First skybox in PCX (rows 384..575). 1 byte/pixel into EMS sky 1.
      ySky = yy - 384
      skyPage = ySky \ 16
      skyRowBase = (ySky AND 15) * SKYSTRIDE
      CALL EmsMap(skyHandle, skyPage, 0)        ' phys slot 0
      DEF SEG = pageFrameSeg
      FOR xx = 0 TO PCXW - 1
        POKE skyRowBase + xx, scan(xx)
      NEXT xx
      DEF SEG
    ELSEIF yy >= 704 AND yy < 704 + SKYH THEN
      ' Second skybox (PCX rows 704..895). Same layout as sky 1, into sky 2 EMS.
      ySky = yy - 704
      skyPage = ySky \ 16
      skyRowBase = (ySky AND 15) * SKYSTRIDE
      CALL EmsMap(sky2Handle, skyPage, 0)
      DEF SEG = pageFrameSeg
      FOR xx = 0 TO PCXW - 1
        POKE skyRowBase + xx, scan(xx)
      NEXT xx
      DEF SEG
    END IF
  NEXT yy

  ' Palette lives at end of file: one 0x0C marker byte + 768 RGB bytes.
  SEEK #pcxF, fileSize - 767       ' 1-based; first RGB byte sits 768 from EOF
  FOR i = 0 TO 255
    PalR(i) = ASC(INPUT$(1, #pcxF)) \ 4
    PalG(i) = ASC(INPUT$(1, #pcxF)) \ 4
    PalB(i) = ASC(INPUT$(1, #pcxF)) \ 4
  NEXT i
  CLOSE #pcxF

  ' Detect the transparency colour. Pure magenta is R~63, G~0, B~63 in VGA scale.
  MagentaIdx = 0
  FOR i = 0 TO 255
    IF PalR(i) >= 55 AND PalG(i) <= 8 AND PalB(i) >= 55 THEN
      MagentaIdx = i
      EXIT FOR
    END IF
  NEXT i
END SUB

SUB BuildColormap
  ' For each (light level 0..31, source colour 0..255), pick the palette index
  ' whose RGB is closest to the source darkened by (31-level)/31. One lookup at
  ' render time replaces the old per-pixel `texVal * 4 - atten` arithmetic.
  FOR lvl = 0 TO 31
    factor = 31 - lvl                      ' 31 = full bright, 0 = full dark
    ' Clamp minimum brightness so far surfaces keep their hue. Without this
    ' the search snaps to the nearest *gray* once the target gets very dark,
    ' which reads as a desaturated/washed-out look.
    IF factor < 8 THEN factor = 8
    FOR c = 0 TO 255
      tR = PalR(c) * factor \ 31
      tG = PalG(c) * factor \ 31
      tB = PalB(c) * factor \ 31
      bestIdx = 0
      bestDist& = 2000000000
      FOR p = 0 TO 255
        dr = PalR(p) - tR
        dg = PalG(p) - tG
        db = PalB(p) - tB
        d& = CLNG(dr) * dr + CLNG(dg) * dg + CLNG(db) * db
        IF d& < bestDist& THEN
          bestDist& = d&
          bestIdx = p
        END IF
      NEXT p
      Colormap(lvl, c) = bestIdx
    NEXT c
  NEXT lvl
END SUB

SUB SetPalette
  ' Push the PCX-loaded palette to VGA. Fog blends the entire palette toward the
  ' current fog tint (fogRcur/fogGcur/fogBcur) at fogLevel>0; distance attenuation
  ' then uses Colormap rows so far surfaces naturally end up at the fogged dark
  ' end of the ramp. UpdateEnvironment pushes a fresh palette whenever any of
  ' fogLevel / fogRcur / fogGcur / fogBcur shifts during a transition.
  OUT &H3C8, 0
  FOR i = 0 TO 255
    IF fogLevel > 0 THEN
      mix = fogLevel
      r = (PalR(i) * (15 - mix) + fogRcur * mix) \ 15
      g = (PalG(i) * (15 - mix) + fogGcur * mix) \ 15
      b = (PalB(i) * (15 - mix) + fogBcur * mix) \ 15
    ELSE
      r = PalR(i)
      g = PalG(i)
      b = PalB(i)
    END IF
    IF r > 63 THEN r = 63
    IF g > 63 THEN g = 63
    IF b > 63 THEN b = 63
    OUT &H3C9, r
    OUT &H3C9, g
    OUT &H3C9, b
  NEXT i
END SUB

SUB UpdateEnvironment
  ' Look up the player's cell EnvMap value, translate to (light, fog, fog tint,
  ' noise) targets, then ease the live values toward them by a small step. The
  ' palette is only re-pushed when one of the four palette-affecting parameters
  ' actually moved this frame.
  pcx = cam.x \ FP: pcy = cam.y \ FP
  IF pcx < 0 THEN pcx = 0
  IF pcx > MSZ - 1 THEN pcx = MSZ - 1
  IF pcy < 0 THEN pcy = 0
  IF pcy > MSZ - 1 THEN pcy = MSZ - 1
  ' optEffects = 0 forces env 0 (clear) regardless of cell, so values lerp back
  ' to neutral instead of snapping.
  IF optEffects THEN
    envT = EnvMap(pcx, pcy)
  ELSE
    envT = 0
  END IF

  ' Defaults (env 0 = clear).
  tgtLight = 0
  tgtFog = 0
  tgtNoise = 0
  tgtFogR = 28: tgtFogG = 28: tgtFogB = 32

  SELECT CASE envT
    CASE 1                                    ' bright
      tgtLight = -8
    CASE 2                                    ' dim
      tgtLight = 6
    CASE 3                                    ' dark
      tgtLight = 18
    CASE 4                                    ' very dark
      tgtLight = 26
    CASE 5                                    ' foggy grey
      tgtFog = 4
      tgtFogR = 28: tgtFogG = 28: tgtFogB = 32
    CASE 6                                    ' hot (orange fog)
      tgtLight = -3
      tgtFog = 3
      tgtFogR = 50: tgtFogG = 25: tgtFogB = 5
    CASE 7                                    ' cold (subtle ice-blue tint)
      tgtLight = 2
      tgtFog = 2
      tgtFogR = 35: tgtFogG = 45: tgtFogB = 58
    CASE 8                                    ' radioactive (subtle olive tint + heavy distortion)
      tgtLight = 2
      tgtFog = 3
      tgtFogR = 30: tgtFogG = 35: tgtFogB = 8
      tgtNoise = 9
    CASE 9                                    ' distorted (noise, no fog)
      tgtNoise = 5
  END SELECT

  palDirty = 0

  ' Light bias: step by 1 toward target each frame.
  IF lightBias < tgtLight THEN
    lightBias = lightBias + 1
  ELSEIF lightBias > tgtLight THEN
    lightBias = lightBias - 1
  END IF

  ' Fog level (palette-affecting).
  IF fogLevel < tgtFog THEN
    fogLevel = fogLevel + 1
    palDirty = -1
  ELSEIF fogLevel > tgtFog THEN
    fogLevel = fogLevel - 1
    palDirty = -1
  END IF

  ' Noise.
  IF noiseLevel < tgtNoise THEN
    noiseLevel = noiseLevel + 1
  ELSEIF noiseLevel > tgtNoise THEN
    noiseLevel = noiseLevel - 1
  END IF

  ' Fog tint (palette-affecting). Step by 1 unit per frame on each channel.
  IF fogRcur < tgtFogR THEN
    fogRcur = fogRcur + 1: palDirty = -1
  ELSEIF fogRcur > tgtFogR THEN
    fogRcur = fogRcur - 1: palDirty = -1
  END IF
  IF fogGcur < tgtFogG THEN
    fogGcur = fogGcur + 1: palDirty = -1
  ELSEIF fogGcur > tgtFogG THEN
    fogGcur = fogGcur - 1: palDirty = -1
  END IF
  IF fogBcur < tgtFogB THEN
    fogBcur = fogBcur + 1: palDirty = -1
  ELSEIF fogBcur > tgtFogB THEN
    fogBcur = fogBcur - 1: palDirty = -1
  END IF

  ' Only repaint the VGA palette when fog or tint actually moved. The palette is
  ' irrelevant while fogLevel stays at 0 - in that case skip the OUT.
  IF palDirty AND (fogLevel > 0 OR tgtFog > 0) THEN CALL SetPalette
END SUB

SUB Render
  ' Y-sheared horizon: pitch shifts the screen-space horizon line.
  ' The world geometry is unchanged - looking up just slides everything down.
  ' Walking head-bob: sine-wave vertical offset on top of pitch.
  vertBob = (Sn(bobPhase) * bobAmp) \ 256
  horizon = HSH + cam.pitch + vertBob
  IF horizon < 1 THEN horizon = 1
  IF horizon > SH - 2 THEN horizon = SH - 2

  ' Force first sky-page map of this frame (EMS slot contents are persistent
  ' across frames, but we play safe).
  prevSkyPage = -1
  prevSky2Page = -1

  ' Eye-height splits the wall projection asymmetrically around the horizon.
  ' eyeF = height above floor; eyeC = distance below ceiling.
  eyeF = cam.z
  eyeC = FP - cam.z

  ' Pre-fill the horizon row itself (the dy>=1 loops below skip it).
  hRow = 2 + horizon * 160
  FOR i = hRow TO hRow + 159: ScrBuf(i) = 0: NEXT i

  ' Animate noise across frames: shift the read offset by a large prime.
  IF noiseLevel > 0 THEN noisePos = (noisePos + 9973) AND 8191

  ' Per-frame leftmost/rightmost ray dir (Lode-style flat-plane interp)
  caPa = Cs(cam.a)
  saPa = Sn(cam.a)
  rdLX = caPa + (CLNG(saPa) * 148) \ 256
  rdLY = saPa - (CLNG(caPa) * 148) \ 256
  rdRX = caPa - (CLNG(saPa) * 148) \ 256
  rdRY = saPa + (CLNG(caPa) * 148) \ 256

  ' Precompute sky column per screen column (depends only on yaw, so once/frame).
  FOR scc = 0 TO SW - 1
    scra = cam.a + ColOff(scc)
    IF scra < 0 THEN scra = scra + FINE
    IF scra >= FINE THEN scra = scra - FINE
    SkyColArr(scc) = (CLNG(scra) * SKYW) \ FINE
  NEXT scc

  DEF SEG = BufSeg

  ' --- Floor cast: rows below the horizon. rowDist uses eyeF (height above floor).
  maxDyF = SH - 1 - horizon
  FOR dy = 1 TO maxDyF
    yF = horizon + dy
    rowDist& = CLNG(eyeF) * projD \ dy
    sxh& = rowDist& * (rdRX - rdLX) \ SW
    syh& = rowDist& * (rdRY - rdLY) \ SW
    fxh& = cam.x * 256& + rowDist& * rdLX + 16384000&
    fyh& = cam.y * 256& + rowDist& * rdLY + 16384000&
    ofsF& = BufPix + CLNG(yF) * 320&

    ' Lighting still sampled at the row's mid-cell (cheap approximation).
    midFx& = fxh& + 160 * sxh&
    midFy& = fyh& + 160 * syh&
    mcX = (midFx& - 16384000) \ 32768
    mcY = (midFy& - 16384000) \ 32768
    IF mcX >= 0 AND mcX < MSZ AND mcY >= 0 AND mcY < MSZ THEN
      rowLight = LMp(mcX, mcY)
      IF Flk(mcX, mcY) THEN rowLight = rowLight + flickerAmt
      IF rowLight < 0 THEN rowLight = 0
      IF rowLight > 15 THEN rowLight = 15
    ELSE
      rowLight = 0
    END IF
    distAtten = rowDist& \ 16
    IF distAtten > 60 THEN distAtten = 60
    totalAtten = distAtten + (15 - rowLight) * 4 + lightBias
    IF totalAtten < 0 THEN totalAtten = 0
    IF totalAtten > 60 THEN totalAtten = 60
    lightIdx = totalAtten \ 2                    ' map 0..60 atten -> 0..30 light level
    IF lightIdx > 31 THEN lightIdx = 31

    ' Pass 1: PEEK texture byte per pixel based on its OWN cell. DEF SEG is
    ' only swapped when the underlying floor texture actually changes
    ' (most adjacent pixels share a cell, so swaps are rare).
    prevFTex = -1
    fBase& = 0
    FOR col = 0 TO SW - 1
      fCellX = (fxh& - 16384000) \ 32768
      fCellY = (fyh& - 16384000) \ 32768
      IF fCellX >= 0 AND fCellX < MSZ AND fCellY >= 0 AND fCellY < MSZ THEN
        fTex = FloorMap(fCellX, fCellY)
      ELSE
        fTex = FloorTex
      END IF
      IF fTex <> prevFTex THEN
        DEF SEG = TexSeg(fTex)
        fBase& = TexOff(fTex)
        prevFTex = fTex
      END IF
      texX = (fxh& \ 256) AND 127
      texY = (fyh& \ 256) AND 127
      RowBuf(col) = PEEK(fBase& + texX * 128 + texY)
      fxh& = fxh& + sxh&
      fyh& = fyh& + syh&
    NEXT col
    DEF SEG = BufSeg
    IF noiseLevel = 0 THEN
      FOR col = 0 TO SW - 1
        POKE ofsF&, Colormap(lightIdx, RowBuf(col))
        ofsF& = ofsF& + 1
      NEXT col
    ELSE
      FOR col = 0 TO SW - 1
        lIdx = lightIdx + (Noise(noisePos AND 8191) * noiseLevel \ 32)
        noisePos = noisePos + 1
        IF lIdx < 0 THEN lIdx = 0
        IF lIdx > 31 THEN lIdx = 31
        POKE ofsF&, Colormap(lIdx, RowBuf(col))
        ofsF& = ofsF& + 1
      NEXT col
    END IF
  NEXT dy

  ' --- Ceiling cast: rows above the horizon. Each pixel decides per-cell
  ' whether to paint the ceiling texture or sample the skybox, so an open-sky
  ' room remains "open" when viewed from outside, and vice versa.
  maxDyC = horizon
  FOR dy = 1 TO maxDyC
    yC = horizon - dy
    rowDist& = CLNG(eyeC) * projD \ dy
    sxh& = rowDist& * (rdRX - rdLX) \ SW
    syh& = rowDist& * (rdRY - rdLY) \ SW
    fxh& = cam.x * 256& + rowDist& * rdLX + 16384000&
    fyh& = cam.y * 256& + rowDist& * rdLY + 16384000&
    ofsC& = BufPix + CLNG(yC) * 320&

    ' Lighting still sampled at the row's mid-cell. Texture and sky-cell flag
    ' are now per-pixel in pass 1.
    midFx& = fxh& + 160 * sxh&
    midFy& = fyh& + 160 * syh&
    mcX = (midFx& - 16384000) \ 32768
    mcY = (midFy& - 16384000) \ 32768
    IF mcX >= 0 AND mcX < MSZ AND mcY >= 0 AND mcY < MSZ THEN
      rowLight = LMp(mcX, mcY)
      IF Flk(mcX, mcY) THEN rowLight = rowLight + flickerAmt
      IF rowLight < 0 THEN rowLight = 0
      IF rowLight > 15 THEN rowLight = 15
    ELSE
      rowLight = 0
    END IF
    distAtten = rowDist& \ 16
    IF distAtten > 60 THEN distAtten = 60
    ceilAtten = distAtten + (15 - rowLight) * 4 + lightBias + 6
    IF ceilAtten < 0 THEN ceilAtten = 0
    IF ceilAtten > 60 THEN ceilAtten = 60
    lightIdx = ceilAtten \ 2
    IF lightIdx > 31 THEN lightIdx = 31

    ' Pre-fill SkyRow1 + SkyRow2 from EMS. Sky 1 -> phys slot 3 (offset C000h),
    ' sky 2 -> phys slot 2 (offset 8000h). Each is its own logical page in its
    ' own handle; the page never changes mid-row because of SKYSTRIDE padding.
    skyYrow = yC
    IF skyYrow > SKYH - 1 THEN skyYrow = SKYH - 1
    IF skyYrow < 0 THEN skyYrow = 0
    skyPg = skyYrow \ 16
    skyInPage = (skyYrow AND 15) * SKYSTRIDE
    IF skyPg <> prevSkyPage THEN
      CALL EmsMap(skyHandle, skyPg, 3)
      prevSkyPage = skyPg
    END IF
    IF skyPg <> prevSky2Page THEN
      CALL EmsMap(sky2Handle, skyPg, 2)
      prevSky2Page = skyPg
    END IF
    sky1RowOff& = &HC000& + CLNG(skyInPage)
    sky2RowOff& = &H8000& + CLNG(skyInPage)
    DEF SEG = pageFrameSeg
    FOR col = 0 TO SW - 1
      sc = SkyColArr(col)
      SkyRow1(col) = PEEK(sky1RowOff& + sc)
      SkyRow2(col) = PEEK(sky2RowOff& + sc)
    NEXT col

    ' Pass 1: per-pixel cell + sky check. Sky pixels write the cached byte with
    ' the high-byte SKY flag (>= 256); ceiling pixels write the texture byte
    ' (0..255). DEF SEG swaps only on cell-texture change.
    prevCTex = -1
    cBase& = 0
    FOR col = 0 TO SW - 1
      cCellX = (fxh& - 16384000) \ 32768
      cCellY = (fyh& - 16384000) \ 32768
      cSkyType = 0
      IF cCellX >= 0 AND cCellX < MSZ AND cCellY >= 0 AND cCellY < MSZ THEN
        cSkyType = IsSkyCell(cCellX, cCellY)
      END IF
      IF cSkyType = 1 THEN
        RowBuf(col) = SkyRow1(col) OR 256                 ' sentinel high bit
      ELSEIF cSkyType = 2 THEN
        RowBuf(col) = SkyRow2(col) OR 256
      ELSE
        IF cCellX >= 0 AND cCellX < MSZ AND cCellY >= 0 AND cCellY < MSZ THEN
          cTex = CeilMap(cCellX, cCellY)
        ELSE
          cTex = CeilTex
        END IF
        IF cTex <> prevCTex THEN
          DEF SEG = TexSeg(cTex)
          cBase& = TexOff(cTex)
          prevCTex = cTex
        END IF
        texX = (fxh& \ 256) AND 127
        texY = (fyh& \ 256) AND 127
        RowBuf(col) = PEEK(cBase& + texX * 128 + texY)
      END IF
      fxh& = fxh& + sxh&
      fyh& = fyh& + syh&
    NEXT col
    ' Pass 2: POKE. Sky pixels (RowBuf >= 256) write directly; ceiling pixels
    ' go through Colormap for lighting.
    DEF SEG = BufSeg
    IF noiseLevel = 0 THEN
      FOR col = 0 TO SW - 1
        v = RowBuf(col)
        IF v >= 256 THEN
          POKE ofsC&, v AND &HFF
        ELSE
          POKE ofsC&, Colormap(lightIdx, v)
        END IF
        ofsC& = ofsC& + 1
      NEXT col
    ELSE
      FOR col = 0 TO SW - 1
        v = RowBuf(col)
        IF v >= 256 THEN
          POKE ofsC&, v AND &HFF
        ELSE
          lIdx = lightIdx + (Noise(noisePos AND 8191) * noiseLevel \ 32)
          noisePos = noisePos + 1
          IF lIdx < 0 THEN lIdx = 0
          IF lIdx > 31 THEN lIdx = 31
          POKE ofsC&, Colormap(lIdx, v)
        END IF
        ofsC& = ofsC& + 1
      NEXT col
    END IF
  NEXT dy

  ' Half-wall tops are painted per column AFTER walls, see end of the wall loop.
  topEyeH = cam.z - FP \ 2

  FOR col = 0 TO SW - 1
    rayA = cam.a + ColOff(col)
    IF rayA < 0 THEN rayA = rayA + FINE
    IF rayA >= FINE THEN rayA = rayA - FINE

    sa = Sn(rayA)
    ca = Cs(rayA)

    ' Unified DDA: walk every cell the ray enters, in distance order.
    ' Separate H/V DDAs miss the diagonal cell at corner-skim rays because
    ' integer rounding sends both to the wrong side; the unified walk hits
    ' both adjacent cells across the corner in successive iterations.
    mx = cam.x \ FP
    my = cam.y \ FP

    IF ca > 0 THEN
      stepX = 1: nextVx& = CLNG(mx + 1) * FP
    ELSEIF ca < 0 THEN
      stepX = -1: nextVx& = CLNG(mx) * FP - 1
    ELSE
      stepX = 0
    END IF
    IF sa > 0 THEN
      stepY = 1: nextHy& = CLNG(my + 1) * FP
    ELSEIF sa < 0 THEN
      stepY = -1: nextHy& = CLNG(my) * FP - 1
    ELSE
      stepY = 0
    END IF

    big& = 2000000000
    IF stepX <> 0 THEN
      tV& = ABS((nextVx& - cam.x) * 256 \ ca)
      dtV& = CLNG(FP) * 256 \ ABS(ca)
    ELSE
      tV& = big&: dtV& = big&
    END IF
    IF stepY <> 0 THEN
      tH& = ABS((nextHy& - cam.y) * 256 \ sa)
      dtH& = CLNG(FP) * 256 \ ABS(sa)
    ELSE
      tH& = big&: dtH& = big&
    END IF

    nH = 0
    DO
      IF tV& <= tH& THEN
        mx = mx + stepX
        IF mx < 0 OR mx >= MSZ THEN EXIT DO
        c = Mp(mx, my)
        IF c >= 4 AND c <= 7 THEN
          ' Diagonal cell: solve for ray hit on the cell diagonal line.
          IF c = 4 OR c = 6 THEN
            Kdiag& = CLNG(mx + my + 1) * FP
            denom = ca + sa
            IF denom <> 0 THEN
              diagT& = (Kdiag& - cam.x - cam.y) * 256& \ denom
            ELSE
              diagT& = -1
            END IF
          ELSE
            Kdiag& = CLNG(mx - my) * FP
            denom = ca - sa
            IF denom <> 0 THEN
              diagT& = (Kdiag& - cam.x + cam.y) * 256& \ denom
            ELSE
              diagT& = -1
            END IF
          END IF
          cellExitT& = tV& + dtV&
          IF tH& < cellExitT& THEN cellExitT& = tH&
          diagHit = 0
          IF diagT& > tV& AND diagT& < cellExitT& THEN
            hDist(nH) = diagT&
            hCell(nH) = c

            hTexSlot(nH) = MapTex(mx, my)
            xHit& = cam.x + CLNG(ca) * diagT& \ 256
            tc = (xHit& - CLNG(mx) * FP) AND 127
            hTexCol(nH) = tc
            hitIsHoriz(nH) = 0
            hLight(nH) = LMp(mx, my)
            hFlicker(nH) = Flk(mx, my)
            nH = nH + 1
            diagHit = -1
          END IF
          IF diagHit THEN EXIT DO
        ELSEIF c = 8 OR c = 9 THEN
          ' Sliding door (K/L = Door 1, O/P = Door 2). K and O slide west; L
          ' and P slide east. Thin E-W slab at the cell's mid-Y.
          openA = DoorOpen(mx, my)
          IF openA < FP AND sa <> 0 THEN
            slabY& = CLNG(my) * FP + (FP \ 2)
            slabT& = (slabY& - cam.y) * 256& \ sa
            cellExitT& = tV& + dtV&
            IF tH& < cellExitT& THEN cellExitT& = tH&
            IF slabT& > tV& AND slabT& < cellExitT& THEN
              xHit& = cam.x + CLNG(ca) * slabT& \ 256
              IF c = 8 THEN
                slabL& = CLNG(mx) * FP
                slabR& = CLNG(mx + 1) * FP - openA
              ELSE
                slabL& = CLNG(mx) * FP + openA
                slabR& = CLNG(mx + 1) * FP
              END IF
              IF xHit& >= slabL& AND xHit& <= slabR& THEN
                hDist(nH) = slabT&
                hCell(nH) = c

                hTexSlot(nH) = MapTex(mx, my)
                ' Texture coord: position along the moving slab (length FP).
                IF c = 8 THEN
                  tc = (xHit& - CLNG(mx) * FP + openA) AND 127
                ELSE
                  tc = (xHit& - CLNG(mx) * FP - openA) AND 127
                END IF
                hTexCol(nH) = tc
                hitIsHoriz(nH) = -1
                hLight(nH) = LMp(mx, my)
                hFlicker(nH) = Flk(mx, my)
                nH = nH + 1
                EXIT DO
              END IF
            END IF
          END IF
        ELSE
          ' Suppress hits on internal half-wall boundaries.
          skipBoundary = 0
          IF c = 2 THEN
            prevC = Mp(mx - stepX, my)
            IF prevC = 2 THEN skipBoundary = -1
          END IF
          IF c > 0 AND NOT skipBoundary THEN
            hDist(nH) = tV&
            hCell(nH) = c

            hTexSlot(nH) = MapTex(mx, my)
            yAtV& = cam.y + (nextVx& - cam.x) * sa \ ca
            tc = yAtV& AND 127
            IF stepX > 0 THEN tc = 127 - tc
            hTexCol(nH) = tc
            hitIsHoriz(nH) = 0
            hLight(nH) = LMp(mx, my)
            hFlicker(nH) = Flk(mx, my)
            nH = nH + 1
            IF c = 3 AND nH < 32 THEN
              vExitT& = tV& + dtV&
              IF stepY = 0 OR vExitT& <= tH& THEN
                hDist(nH) = vExitT&
                hCell(nH) = c

                hTexSlot(nH) = MapTex(mx, my)
                farVx& = nextVx& + stepX * FP
                yAtFar& = cam.y + (farVx& - cam.x) * sa \ ca
                tc = yAtFar& AND 127
                IF stepX > 0 THEN tc = 127 - tc
                hTexCol(nH) = tc
                hitIsHoriz(nH) = 0
                hLight(nH) = LMp(mx, my)
                hFlicker(nH) = Flk(mx, my)
                nH = nH + 1
              END IF
            END IF
            IF c = 1 THEN EXIT DO
            IF nH >= 32 THEN EXIT DO
          END IF
        END IF
        nextVx& = nextVx& + stepX * FP
        tV& = tV& + dtV&
      ELSE
        my = my + stepY
        IF my < 0 OR my >= MSZ THEN EXIT DO
        c = Mp(mx, my)
        IF c >= 4 AND c <= 7 THEN
          IF c = 4 OR c = 6 THEN
            Kdiag& = CLNG(mx + my + 1) * FP
            denom = ca + sa
            IF denom <> 0 THEN
              diagT& = (Kdiag& - cam.x - cam.y) * 256& \ denom
            ELSE
              diagT& = -1
            END IF
          ELSE
            Kdiag& = CLNG(mx - my) * FP
            denom = ca - sa
            IF denom <> 0 THEN
              diagT& = (Kdiag& - cam.x + cam.y) * 256& \ denom
            ELSE
              diagT& = -1
            END IF
          END IF
          cellExitT& = tH& + dtH&
          IF tV& < cellExitT& THEN cellExitT& = tV&
          diagHit = 0
          IF diagT& > tH& AND diagT& < cellExitT& THEN
            hDist(nH) = diagT&
            hCell(nH) = c

            hTexSlot(nH) = MapTex(mx, my)
            xHit& = cam.x + CLNG(ca) * diagT& \ 256
            tc = (xHit& - CLNG(mx) * FP) AND 127
            hTexCol(nH) = tc
            hitIsHoriz(nH) = -1
            hLight(nH) = LMp(mx, my)
            hFlicker(nH) = Flk(mx, my)
            nH = nH + 1
            diagHit = -1
          END IF
          IF diagHit THEN EXIT DO
        ELSEIF c = 8 OR c = 9 THEN
          openA = DoorOpen(mx, my)
          IF openA < FP AND sa <> 0 THEN
            slabY& = CLNG(my) * FP + (FP \ 2)
            slabT& = (slabY& - cam.y) * 256& \ sa
            cellExitT& = tH& + dtH&
            IF tV& < cellExitT& THEN cellExitT& = tV&
            IF slabT& > tH& AND slabT& < cellExitT& THEN
              xHit& = cam.x + CLNG(ca) * slabT& \ 256
              IF c = 8 THEN
                slabL& = CLNG(mx) * FP
                slabR& = CLNG(mx + 1) * FP - openA
              ELSE
                slabL& = CLNG(mx) * FP + openA
                slabR& = CLNG(mx + 1) * FP
              END IF
              IF xHit& >= slabL& AND xHit& <= slabR& THEN
                hDist(nH) = slabT&
                hCell(nH) = c

                hTexSlot(nH) = MapTex(mx, my)
                IF c = 8 THEN
                  tc = (xHit& - CLNG(mx) * FP + openA) AND 127
                ELSE
                  tc = (xHit& - CLNG(mx) * FP - openA) AND 127
                END IF
                hTexCol(nH) = tc
                hitIsHoriz(nH) = -1
                hLight(nH) = LMp(mx, my)
                hFlicker(nH) = Flk(mx, my)
                nH = nH + 1
                EXIT DO
              END IF
            END IF
          END IF
        ELSE
          skipBoundary = 0
          IF c = 2 THEN
            prevC = Mp(mx, my - stepY)
            IF prevC = 2 THEN skipBoundary = -1
          END IF
          IF c > 0 AND NOT skipBoundary THEN
            hDist(nH) = tH&
            hCell(nH) = c

            hTexSlot(nH) = MapTex(mx, my)
            xAtH& = cam.x + (nextHy& - cam.y) * ca \ sa
            tc = xAtH& AND 127
            IF stepY < 0 THEN tc = 127 - tc
            hTexCol(nH) = tc
            hitIsHoriz(nH) = -1
            hLight(nH) = LMp(mx, my)
            hFlicker(nH) = Flk(mx, my)
            nH = nH + 1
            IF c = 3 AND nH < 32 THEN
              hExitT& = tH& + dtH&
              IF stepX = 0 OR hExitT& <= tV& THEN
                hDist(nH) = hExitT&
                hCell(nH) = c

                hTexSlot(nH) = MapTex(mx, my)
                farHy& = nextHy& + stepY * FP
                xAtFar& = cam.x + (farHy& - cam.y) * ca \ sa
                tc = xAtFar& AND 127
                IF stepY < 0 THEN tc = 127 - tc
                hTexCol(nH) = tc
                hitIsHoriz(nH) = -1
                hLight(nH) = LMp(mx, my)
                hFlicker(nH) = Flk(mx, my)
                nH = nH + 1
              END IF
            END IF
            IF c = 1 THEN EXIT DO
            IF nH >= 32 THEN EXIT DO
          END IF
        END IF
        nextHy& = nextHy& + stepY * FP
        tH& = tH& + dtH&
      END IF
    LOOP

    ' Hits are sorted ascending by distance; draw far->near for painter's algo.
    FOR ih = nH - 1 TO 0 STEP -1
      dist& = hDist(ih)
      c = hCell(ih)
      tCol = hTexCol(ih)
      isHoriz = hitIsHoriz(ih)

      isHalf = (c = 2)         ' 9-12 are full-height but see-through
      tid = (c - 1) AND 3

      dist& = (dist& * Fc(col)) \ 256
      IF dist& < 8 THEN dist& = 8
      wallH = CLNG(FP) * projD \ dist&
      IF wallH < 1 THEN wallH = 1

      ' Asymmetric projection around horizon based on eye height.
      ' Full wall (world z 0..FP): bottom = horizon + eyeF*projD/dist,
      '                            top    = horizon - eyeC*projD/dist.
      ' Half-wall (world z 0..FP/2): top sits at horizon - (FP/2 - eyeF)*projD/dist
      '                              (can fall *below* horizon when eyeF > FP/2).
      botOff = CLNG(eyeF) * projD \ dist&
      bot = horizon + botOff
      IF isHalf THEN
        top = horizon - (CLNG(FP \ 2 - eyeF) * projD \ dist&)
      ELSE
        top = horizon - (CLNG(eyeC) * projD \ dist&)
      END IF
      drawTop = top: drawBot = bot
      IF drawTop < 0 THEN drawTop = 0
      IF drawBot > SH - 1 THEN drawBot = SH - 1

      texStep = CLNG(TSZ) * 256& \ wallH    ' TSZ*256 = 32768 overflows INT; force LONG
      IF texStep < 1 THEN texStep = 1
      IF isHalf THEN
        ' +1 row to skip the texture's grout band at row TSZ/2; otherwise the
        ' front face's first row reads a uniform-dark texel and looks like a
        ' gap where the top meets the side.
        texPos& = CLNG(drawTop - top) * texStep + (TSZ \ 2 + 1) * 256
      ELSE
        texPos& = CLNG(drawTop - top) * texStep
      END IF

      ' Combine distance + cell light + global bias + horiz-face bias into a
      ' 0..60 atten, then divide by 2 to pick a Colormap row (0..31 = light idx).
      lightLvl = hLight(ih)
      IF hFlicker(ih) THEN lightLvl = lightLvl + flickerAmt
      IF lightLvl < 0 THEN lightLvl = 0
      IF lightLvl > 15 THEN lightLvl = 15
      lightAtten = (15 - lightLvl) * 4
      distAtten = dist& \ 16
      IF distAtten > 60 THEN distAtten = 60
      totalAtten = distAtten + lightAtten + lightBias
      IF isHoriz THEN totalAtten = totalAtten + 4
      IF totalAtten < 0 THEN totalAtten = 0
      IF totalAtten > 60 THEN totalAtten = 60
      lightIdx = totalAtten \ 2
      IF lightIdx > 31 THEN lightIdx = 31

      wallTexIdx = hTexSlot(ih)
      wTexBase& = TexOff(wallTexIdx) + CLNG(tCol) * 128   ' start of this column
      ofs& = BufPix + CLNG(drawTop) * 320& + col

      ' Pass 1: PEEK texture bytes into RowBuf[y]. DEF SEG set once.
      DEF SEG = TexSeg(wallTexIdx)
      tpos& = texPos&
      FOR y = drawTop TO drawBot
        RowBuf(y) = PEEK(wTexBase& + ((tpos& \ 256) AND 127))
        tpos& = tpos& + texStep
      NEXT y
      ' Pass 2: apply colormap + POKE. DEF SEG = BufSeg once.
      DEF SEG = BufSeg
      IF noiseLevel = 0 THEN
        FOR y = drawTop TO drawBot
          texVal = RowBuf(y)
          IF texVal <> MagentaIdx THEN
            POKE ofs&, Colormap(lightIdx, texVal)
          END IF
          ofs& = ofs& + 320
        NEXT y
      ELSE
        FOR y = drawTop TO drawBot
          texVal = RowBuf(y)
          IF texVal <> MagentaIdx THEN
            lIdx = lightIdx + (Noise(noisePos AND 8191) * noiseLevel \ 32)
            noisePos = noisePos + 1
            IF lIdx < 0 THEN lIdx = 0
            IF lIdx > 31 THEN lIdx = 31
            POKE ofs&, Colormap(lIdx, texVal)
          END IF
          ofs& = ofs& + 320
        NEXT y
      END IF
    NEXT ih

    ' Half-wall top: scan only the rows above the closest half-wall's front
    ' face, using the same wallTop formula so the seam joins pixel-exact.
    ' Painted AFTER walls so it overdraws far walls visible through the top;
    ' the FP/2-plane cell-sample masks it to the actual half-wall footprint,
    ' and the scanTo cap prevents overdrawing the half-wall's own front face.
    IF cam.z > FP \ 2 AND nH > 0 THEN
      hCell0 = hCell(0)
      IF hCell0 >= 5 AND hCell0 <= 8 THEN
        dist0& = (hDist(0) * Fc(col)) \ 256
        IF dist0& < 8 THEN dist0& = 8
        wallTop0 = horizon - (CLNG(FP \ 2 - eyeF) * projD \ dist0&)
        scanFrom = horizon + 1
        IF scanFrom < 0 THEN scanFrom = 0
        ' Overlap the front face by 1 row so any sub-pixel mismatch between
        ' wallTop0 and the painter's `top` can't leave a stone-colored row.
        scanTo = wallTop0
        IF scanTo >= SH THEN scanTo = SH - 1
        IF scanTo >= scanFrom THEN
          rayDirX = rdLX + (CLNG(col) * (rdRX - rdLX)) \ SW
          rayDirY = rdLY + (CLNG(col) * (rdRY - rdLY)) \ SW
          FOR Y = scanFrom TO scanTo
            dyT = Y - horizon
            rowDist& = CLNG(topEyeH) * projD \ dyT
            fxh& = cam.x * 256& + rowDist& * rayDirX + 16384000&
            fyh& = cam.y * 256& + rowDist& * rayDirY + 16384000&
            cellX = (fxh& - 16384000) \ 32768
            cellY = (fyh& - 16384000) \ 32768
            IF cellX >= 0 AND cellX < MSZ AND cellY >= 0 AND cellY < MSZ THEN
              cT = Mp(cellX, cellY)
              IF cT = 2 THEN
                topTexIdx = MapTex(cellX, cellY)
                texX = (fxh& \ 256) AND 127
                texY = (fyh& \ 256) AND 127
                DEF SEG = TexSeg(topTexIdx)
                texVal = PEEK(TexOff(topTexIdx) + texX * 128 + texY)
                DEF SEG = BufSeg
                IF texVal <> MagentaIdx THEN
                  cellLight = LMp(cellX, cellY)
                  IF Flk(cellX, cellY) THEN cellLight = cellLight + flickerAmt
                  IF cellLight < 0 THEN cellLight = 0
                  IF cellLight > 15 THEN cellLight = 15
                  distAtten = rowDist& \ 16
                  IF distAtten > 60 THEN distAtten = 60
                  totalAtten = distAtten + (15 - cellLight) * 4 + lightBias
                  IF totalAtten < 0 THEN totalAtten = 0
                  IF totalAtten > 60 THEN totalAtten = 60
                  lIdx = totalAtten \ 2
                  IF lIdx > 31 THEN lIdx = 31
                  IF noiseLevel > 0 THEN
                    lIdx = lIdx + (Noise(noisePos AND 8191) * noiseLevel \ 32)
                    noisePos = noisePos + 1
                    IF lIdx < 0 THEN lIdx = 0
                    IF lIdx > 31 THEN lIdx = 31
                  END IF
                  ofs& = BufPix + CLNG(Y) * 320& + col
                  POKE ofs&, Colormap(lIdx, texVal)
                END IF
              END IF
            END IF
          NEXT Y
        END IF
      END IF
    END IF
  NEXT col
  DEF SEG
END SUB

SUB FindMenuColors
  ' Pick brightest + darkest palette entries (skipping magenta) to use for the
  ' menu's text foreground and background. The PCX palette varies between
  ' atlases, so we pick at runtime rather than hardcoding indices.
  brMax = -1
  brMin = 1000
  textFg = 15
  textBg = 0
  FOR i = 0 TO 255
    IF i <> MagentaIdx THEN
      lum = PalR(i) + PalG(i) + PalB(i)
      IF lum > brMax THEN brMax = lum: textFg = i
      IF lum < brMin THEN brMin = lum: textBg = i
    END IF
  NEXT i
END SUB

FUNCTION OnOff$ (v AS INTEGER)
  IF v THEN OnOff$ = " ON " ELSE OnOff$ = " OFF"
END FUNCTION

SUB DrawMenu
  ' Render the pause menu over the just-blitted frame. SCREEN 13 accepts only a
  ' single-argument COLOR (foreground), so we paint the panel background and the
  ' selection bar manually with POKEs to A000:, then PRINT glyphs on top.
  '   Panel: LOCATE rows 7..19, cols 12..29  =>  pixels y 48..151, x 88..231.
  '   Selection bar: a single 8-px row at LOCATE (10+menuSel).
  DEF SEG = &HA000
  FOR y = 48 TO 159
    rowBase& = CLNG(y) * 320&
    FOR x = 88 TO 239
      POKE rowBase& + x, textBg
    NEXT x
  NEXT y
  ' Selection highlight bar.
  selPxY = (10 + menuSel - 1) * 8
  FOR y = selPxY TO selPxY + 7
    rowBase& = CLNG(y) * 320&
    FOR x = 88 TO 239
      POKE rowBase& + x, textFg
    NEXT x
  NEXT y
  DEF SEG

  ' Title.
  COLOR textFg
  LOCATE 8, 15: PRINT "WOLFY MENU"

  ' Items.
  FOR i = 0 TO 4
    IF i = menuSel THEN COLOR textBg ELSE COLOR textFg
    LOCATE 10 + i, 13
    SELECT CASE i
      CASE 0: PRINT "Mouse Y look " + OnOff$(optMouseY)
      CASE 1: PRINT "Head bob     " + OnOff$(optBob)
      CASE 2: PRINT "Env effects  " + OnOff$(optEffects)
      CASE 3: PRINT "VSync        " + OnOff$(optVsync)
      CASE 4: PRINT "   Exit game    "
    END SELECT
  NEXT i

  COLOR textFg
  LOCATE 17, 13: PRINT "Up/Dn  Enter"
  LOCATE 18, 13: PRINT "Esc to close"
END SUB

SUB DrawMap
  ' Top-down map view. Player stays at screen (160, 100); the map rotates so the
  ' direction the player is FACING is always up on screen. Tile size = 32 px,
  ' 1 cell = FP (=128) world units, so 1 screen pixel = WSTEP = 4 world units.
  '
  ' Rotation: screen-up direction in world = (cos a, sin a) (the camera's
  ' forward vector), screen-right direction = (-sin a, cos a) (player's right
  ' when looking forward). All values stay in 1/256 fixed-point until the final
  ' \ 256 divide. Per-column step is constant for the whole frame; per-row
  ' start values change with sy and are computed once per row.
  CONST WSTEP = 4
  CONST TEXMASK = 127

  baseOfs& = BufPix
  cosA = Cs(cam.a)               ' *256
  sinA = Sn(cam.a)               ' *256
  ' Per-column world step (constant): +sx by 1 screen pixel adds these to acc.
  stepX& = -CLNG(sinA) * WSTEP
  stepY& = CLNG(cosA) * WSTEP

  FOR sy = 0 TO SH - 1
    dsy = sy - 100
    ' Accumulator starts at the left edge of the row (dsx = -160).
    accX& = -CLNG(dsy) * cosA * WSTEP + CLNG(160) * sinA * WSTEP
    accY& = -CLNG(dsy) * sinA * WSTEP - CLNG(160) * cosA * WSTEP
    rowOfs& = baseOfs& + CLNG(sy) * 320&

    ' Pass 1: PEEK each pixel's texture byte into RowBuf.
    prevSlot = -1
    texBase& = 0
    FOR sx = 0 TO SW - 1
      worldX& = CLNG(cam.x) + accX& \ 256
      worldY& = CLNG(cam.y) + accY& \ 256
      texX = worldX& AND TEXMASK
      texY = worldY& AND TEXMASK
      cellX = (worldX& - texX) \ 128
      cellY = (worldY& - texY) \ 128
      IF cellX >= 0 AND cellX < MSZ AND cellY >= 0 AND cellY < MSZ THEN
        cell = Mp(cellX, cellY)
        IF cell = 8 THEN
          ' West-sliding door (K = Door 1, O = Door 2). Visible from
          ' texX 0..(FP-1-openA); texture column shifted by +openA.
          openA = DoorOpen(cellX, cellY)
          IF texX < FP - openA THEN
            slot = MapTex(cellX, cellY)
            texSampX = (texX + openA) AND TEXMASK
          ELSE
            slot = FloorMap(cellX, cellY)
            texSampX = texX
          END IF
        ELSEIF cell = 9 THEN
          ' East-sliding door (L = Door 1, P = Door 2). Visible from
          ' texX openA..(FP-1); texture column shifted by -openA.
          openA = DoorOpen(cellX, cellY)
          IF texX >= openA THEN
            slot = MapTex(cellX, cellY)
            texSampX = (texX - openA) AND TEXMASK
          ELSE
            slot = FloorMap(cellX, cellY)
            texSampX = texX
          END IF
        ELSEIF cell >= 4 AND cell <= 7 THEN
          ' Diagonal corner cells: only the filled half draws the wall texture;
          ' the open half reveals the floor underneath.
          isFilled = 0
          SELECT CASE cell
            CASE 4: IF texX + texY < FP THEN isFilled = -1
            CASE 5: IF texX > texY THEN isFilled = -1
            CASE 6: IF texX + texY > FP THEN isFilled = -1
            CASE 7: IF texX < texY THEN isFilled = -1
          END SELECT
          IF isFilled THEN
            slot = MapTex(cellX, cellY)
          ELSE
            slot = FloorMap(cellX, cellY)
          END IF
          texSampX = texX
        ELSEIF cell = 0 OR cell = 2 THEN
          slot = FloorMap(cellX, cellY)
          texSampX = texX
        ELSEIF cell >= 1 AND cell <= &HB THEN
          slot = MapTex(cellX, cellY)
          texSampX = texX
        ELSE
          slot = FloorTex
          texSampX = texX
        END IF
        IF slot <> prevSlot THEN
          DEF SEG = TexSeg(slot)
          texBase& = TexOff(slot)
          prevSlot = slot
        END IF
        RowBuf(sx) = PEEK(texBase& + texSampX * 128 + texY)
      ELSE
        RowBuf(sx) = 0
      END IF
      accX& = accX& + stepX&
      accY& = accY& + stepY&
    NEXT sx

    ' Pass 2: copy the row into ScrBuf in one segment.
    DEF SEG = BufSeg
    ofs& = rowOfs&
    FOR sx = 0 TO SW - 1
      POKE ofs&, RowBuf(sx)
      ofs& = ofs& + 1
    NEXT sx
  NEXT sy
  DEF SEG
END SUB

' --- LIM EMS 3.2+ interface (INT 67h). ----------------------------------------
' We rely on EMM386 (or NTVDM's emulated EMS) being present. EmsInit detects the
' driver and grabs the 64 KB page frame segment. Each page is 16 KB; we map a
' logical page from a handle into one of the 4 physical slots (0..3) of the
' page frame, then access it via PEEK/POKE at pageFrameSeg : slot*&H4000 + off.
SUB EmsInit
  ' fn 40h - get status; AH=0 on success.
  InR.ax = &H4000
  CALL Interrupt(&H67, InR, OutR)
  IF (OutR.ax AND &HFF00) <> 0 THEN
    emsAvailable = 0
    EXIT SUB
  END IF
  ' fn 41h - get page frame segment.
  InR.ax = &H4100
  CALL Interrupt(&H67, InR, OutR)
  IF (OutR.ax AND &HFF00) <> 0 THEN
    emsAvailable = 0
    EXIT SUB
  END IF
  pageFrameSeg = OutR.bx
  emsAvailable = -1
END SUB

SUB EmsAlloc (numPages AS INTEGER, handleOut AS INTEGER)
  ' fn 43h - allocate handle + pages. Returns handle in DX.
  InR.ax = &H4300
  InR.bx = numPages
  CALL Interrupt(&H67, InR, OutR)
  IF (OutR.ax AND &HFF00) <> 0 THEN
    handleOut = -1
  ELSE
    handleOut = OutR.dx
  END IF
END SUB

SUB EmsMap (handle AS INTEGER, logicalPage AS INTEGER, physicalSlot AS INTEGER)
  ' fn 44h - map logical page into a physical slot of the page frame.
  ' AX = 4400h + physical slot (0..3); BX = logical page; DX = handle.
  InR.ax = &H4400 + (physicalSlot AND 3)
  InR.bx = logicalPage
  InR.dx = handle
  CALL Interrupt(&H67, InR, OutR)
END SUB

SUB EmsRelease (handle AS INTEGER)
  ' fn 45h - release a handle (frees its pages).
  InR.ax = &H4500
  InR.dx = handle
  CALL Interrupt(&H67, InR, OutR)
END SUB
