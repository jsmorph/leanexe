module

@[expose] public section

/-!
The 5 x 7 glyphs of the characters `0x20` to `0x7E` for the ESP32-C3 board's display, from the
misc-fixed font `5x7.bdf` of X.Org's `font-misc-misc`, which its file marks as public domain.
`glyph c` gives the five columns of character `c`'s cell, column 0 in the low byte, each column's
bit 0 the top row, the order of an SSD1306 page byte.  A balanced tree of comparisons chooses
among the 95 glyphs.  `tests/baremetal/bdf_glyphs.py` wrote the function from the font.
-/

namespace TestSupport.RV32.Font5x7

/-- The five columns of the glyph of the character `c`, from `0x20` to `0x7E`. -/
def glyph (c : UInt64) : UInt64 :=
  if c < 0x4F then
    if c < 0x37 then
      if c < 0x2B then
        if c < 0x25 then
          if c < 0x22 then
            if c < 0x21 then
              0x0000000000
            else
              0x00002F0000
          else
            if c < 0x23 then
              0x0007000700
            else
              if c < 0x24 then
                0x143E143E14
              else
                0x102A3E2A04
        else
          if c < 0x28 then
            if c < 0x26 then
              0x0032040813
            else
              if c < 0x27 then
                0x0020142A14
              else
                0x0000070000
          else
            if c < 0x29 then
              0x0000211E00
            else
              if c < 0x2A then
                0x00001E2100
              else
                0x002A1C2A00
      else
        if c < 0x31 then
          if c < 0x2E then
            if c < 0x2C then
              0x08083E0808
            else
              if c < 0x2D then
                0x0010304000
              else
                0x0008080808
          else
            if c < 0x2F then
              0x0000303000
            else
              if c < 0x30 then
                0x0002040810
              else
                0x001E211E00
        else
          if c < 0x34 then
            if c < 0x32 then
              0x00203F2200
            else
              if c < 0x33 then
                0x0026293122
              else
                0x001B252511
          else
            if c < 0x35 then
              0x00083F0A0C
            else
              if c < 0x36 then
                0x0019252517
              else
                0x001825251E
    else
      if c < 0x43 then
        if c < 0x3D then
          if c < 0x3A then
            if c < 0x38 then
              0x00030D3101
            else
              if c < 0x39 then
                0x001A25251A
              else
                0x001E292906
          else
            if c < 0x3B then
              0x0000363600
            else
              if c < 0x3C then
                0x0000163640
              else
                0x0022140800
        else
          if c < 0x40 then
            if c < 0x3E then
              0x0014141414
            else
              if c < 0x3F then
                0x0008142200
              else
                0x0006290200
          else
            if c < 0x41 then
              0x000E2D211E
            else
              if c < 0x42 then
                0x003E09093E
              else
                0x001A25253F
      else
        if c < 0x49 then
          if c < 0x46 then
            if c < 0x44 then
              0x001221211E
            else
              if c < 0x45 then
                0x001E21213F
              else
                0x002125253F
          else
            if c < 0x47 then
              0x000105053F
            else
              if c < 0x48 then
                0x003A29211E
              else
                0x003F04043F
        else
          if c < 0x4C then
            if c < 0x4A then
              0x00213F2100
            else
              if c < 0x4B then
                0x001F202010
              else
                0x0021120C3F
          else
            if c < 0x4D then
              0x002020203F
            else
              if c < 0x4E then
                0x003F06063F
              else
                0x003F18063F
  else
    if c < 0x67 then
      if c < 0x5B then
        if c < 0x55 then
          if c < 0x52 then
            if c < 0x50 then
              0x001E21211E
            else
              if c < 0x51 then
                0x000609093F
              else
                0x005E21311E
          else
            if c < 0x53 then
              0x002619093F
            else
              if c < 0x54 then
                0x0012292512
              else
                0x00013F0100
        else
          if c < 0x58 then
            if c < 0x56 then
              0x001F20201F
            else
              if c < 0x57 then
                0x000F30300F
              else
                0x003F18183F
          else
            if c < 0x59 then
              0x00330C0C33
            else
              if c < 0x5A then
                0x0007380700
              else
                0x0023252931
      else
        if c < 0x61 then
          if c < 0x5E then
            if c < 0x5C then
              0x0021213F00
            else
              if c < 0x5D then
                0x0010080402
              else
                0x003F212100
          else
            if c < 0x5F then
              0x0002010200
            else
              if c < 0x60 then
                0x0020202020
              else
                0x0000020100
        else
          if c < 0x64 then
            if c < 0x62 then
              0x003C142418
            else
              if c < 0x63 then
                0x001824243F
              else
                0x0000242418
          else
            if c < 0x65 then
              0x003F242418
            else
              if c < 0x66 then
                0x00082C3418
              else
                0x0002093E08
    else
      if c < 0x73 then
        if c < 0x6D then
          if c < 0x6A then
            if c < 0x68 then
              0x004C545428
            else
              if c < 0x69 then
                0x003804043F
              else
                0x00203D2400
          else
            if c < 0x6B then
              0x003D402000
            else
              if c < 0x6C then
                0x002014083F
              else
                0x00203F2100
        else
          if c < 0x70 then
            if c < 0x6E then
              0x00380C083C
            else
              if c < 0x6F then
                0x003804043C
              else
                0x0018242418
          else
            if c < 0x71 then
              0x001824247C
            else
              if c < 0x72 then
                0x007C242418
              else
                0x000804043C
      else
        if c < 0x79 then
          if c < 0x76 then
            if c < 0x74 then
              0x0014342C28
            else
              if c < 0x75 then
                0x0020241F04
              else
                0x003C20201C
          else
            if c < 0x77 then
              0x001C201C00
            else
              if c < 0x78 then
                0x003C30303C
              else
                0x0024181824
        else
          if c < 0x7C then
            if c < 0x7A then
              0x001C20500C
            else
              if c < 0x7B then
                0x00242C3424
              else
                0x00211E0400
          else
            if c < 0x7D then
              0x00003F0000
            else
              if c < 0x7E then
                0x00041E2100
              else
                0x0001020102

end TestSupport.RV32.Font5x7
