#!/usr/bin/env bash
# OPTIONAL local speed-up, not needed for a normal build.
#
# If you already have a built Physlib checkout at the commit pinned in lakefile.toml,
# this symlinks it and its downloaded packages (Mathlib etc.) into .lake/packages, so this
# project reuses them instead of cloning and building Mathlib/Physlib again.
#
# Usage: PHYSLIB=/path/to/physlib bash scripts/link-physlib-packages.sh
set -euo pipefail
: "${PHYSLIB:?set PHYSLIB to the path of a built Physlib checkout}"
PHYSLIB="$(cd "$PHYSLIB" && pwd)"
cd "$(dirname "$0")/.."
want="$(grep -E '^rev *=' lakefile.toml | head -1 | sed -E 's/.*"(.*)".*/\1/')"
have="$(git -C "$PHYSLIB" rev-parse HEAD)"
if [ "$want" != "$have" ]; then
  echo "warning: $PHYSLIB is at $have but lakefile.toml pins $want" >&2
fi
mkdir -p .lake/packages
for d in "$PHYSLIB"/.lake/packages/*; do
  ln -sfn "$d" ".lake/packages/$(basename "$d")"
done
ln -sfn "$PHYSLIB" .lake/packages/physlib
ls -l .lake/packages
