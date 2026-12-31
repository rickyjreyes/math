#!/usr/bin/env bash
# Compile every manuscript to dist/submission-ready/. This only compiles: it never changes a
# tracked PDF or the published catalogue. See scripts/manuscripts.py for those steps.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export ROOT DIST="$ROOT/dist/submission-ready"
# Fixed timestamps and trailer IDs make rebuilds byte-identical with the same TeX release.
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1798675200}" FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C.UTF-8
cd "$ROOT"
rm -rf "$DIST"
mkdir -p "$DIST"

compile() {
  local kind="$1" src="$2" name="$3" stem out pass
  stem="$(basename "$src" .tex)"
  out="$ROOT/.build/$name"
  rm -rf "$out"; mkdir -p "$out"
  cd "$ROOT/$(dirname "$src")"
  for pass in 1 2 3 4 5; do
    pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -jobname="$stem" \
      -output-directory="$out" "\\pdftrailerid{$name}\\input{$stem.tex}" >"$out/pass$pass.log" 2>&1 \
      || { echo "FAILED $src"; tail -100 "$out/pass$pass.log"; return 1; }
    if [ "$pass" -eq 1 ] && grep -q '^\\bibdata' "$out/$stem.aux"; then
      ( cd "$out" && BIBINPUTS="$ROOT/$(dirname "$src"):" bibtex "$stem" >bibtex.log ) || { echo "FAILED bibtex $src"; cat "$out/bibtex.log"; return 1; }
    fi
    if [ "$pass" -ge 3 ] && ! grep -qE 'Rerun (to get|LaTeX)' "$out/$stem.log"; then break; fi
  done
  cp "$out/$stem.log" "$out/final.log"
  test -s "$out/$stem.pdf"
  cp "$out/$stem.pdf" "$DIST/$name.pdf"
  echo "Compiled $kind $name"
}
export -f compile

python3 scripts/manuscripts.py list >"$DIST/.list"
tr '\t' '\n' <"$DIST/.list" | xargs -d '\n' -n 3 -P "$(nproc)" bash -c 'set -euo pipefail; compile "$@"' _
expected="$(wc -l <"$DIST/.list")"
rm "$DIST/.list"
actual="$(find "$DIST" -name '*.pdf' | wc -l)"
test "$actual" -eq "$expected"
echo "Produced $actual PDFs in dist/submission-ready"
