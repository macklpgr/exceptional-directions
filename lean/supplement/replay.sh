#!/bin/sh
set -eu

case "${1-}" in
  /*) packages=$1 ;;
  *) echo "Usage: $0 /absolute/path/to/.lake/packages" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean"}
if [ ! -x "$lean" ] || [ ! -r "$packages/mathlib/.lake/build/lib/lean/Mathlib/MeasureTheory/Measure/Real.olean" ]; then
  echo "Expected Lean 4.37.1 and built mathlib packages. See README.md." >&2
  exit 1
fi
version=$(nice -n 10 "$lean" --version)
echo "$version"
case "$version" in
  "Lean (version 4.37.1,"*) ;;
  *) echo "This replay requires Lean 4.37.1." >&2; exit 1 ;;
esac

build=$(mktemp -d ./.lean-check.XXXXXX)
trap 'rm -rf "$build"' EXIT
trap 'exit 1' HUP INT TERM
LEAN_PATH=$build
for lib in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
export LEAN_PATH
nice -n 10 "$lean" -j1 -DwarningAsError=true -o "$build/Grid.olean" Grid.lean
nice -n 10 "$lean" -j1 -DwarningAsError=true -o "$build/Incidence.olean" Incidence.lean
nice -n 10 "$lean" -j1 -DwarningAsError=true -o "$build/Strips.olean" Strips.lean
nice -n 10 "$lean" -j1 -DwarningAsError=true Transverse.lean
