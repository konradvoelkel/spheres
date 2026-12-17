#!/usr/bin/env bash
# Cuts the site's text fonts from the Noto fonts (Debian/Ubuntu: fonts-noto-core) into this folder. The site ships them
# so that a page has the same line breaks for every reader and on GitHub's runner. Run it only to change the characters
# or the version; the results are committed. Needs pyftsubset (fonttools) with brotli.
#   web/assets/fonts/subset.sh [FOLDER WITH THE TTF FILES]
set -euo pipefail
from=${1:-/usr/share/fonts/truetype/noto}
cd "$(dirname "$0")"
# Latin with the accents of European names, Greek, punctuation, super- and subscripts, letterlike signs (ℤ, ℚ)
text=U+0020-017F,U+0218-021B,U+02B0-02B8,U+02C6-02DD,U+02E0-02E3,U+0300-0304,U+0307-0308,U+030A-030C,U+0338
text+=,U+0386-03CE,U+03D1,U+03D5,U+03F5,U+1D2C-1D6A,U+2000-206F,U+2070-209C,U+20AC,U+2100-214F,U+2C7C
# arrows, operators, brackets, and the alphabets of 𝔸 𝔽 𝔾 𝕊 𝟙, 𝒜 and 𝐊: Noto Sans itself has none of them
math=U+2190-22FF,U+2308-230B,U+27E6-27EF,U+27F5-27FF,U+2925,U+2964,U+2A00-2A06,U+2A2F,U+2A7D,U+2A7E
math+=,U+1D400-1D419,U+1D49C-1D4B5,U+1D4D0-1D4E9,U+1D538-1D550,U+1D7D8-1D7E1
# marks of the cells and of the buttons
marks=U+25A0-25FF,U+2605,U+2606,U+2630,U+26A0,U+2713-2717
# --hinting: without it the letters stand unevenly on screens of ordinary resolution (15 kB more per file)
cut_font() { # source, characters
  pyftsubset "$from/$1.ttf" --unicodes="$2" --output-file="$1.woff2" --flavor=woff2 --hinting \
    --layout-features+=tnum,lnum --name-IDs='*' --drop-tables+=MATH
}
for weight in Regular SemiBold Bold Italic; do cut_font "NotoSans-$weight" "$text"; done
cut_font NotoSansMath-Regular "$math"
cut_font NotoSansSymbols2-Regular "$marks"
