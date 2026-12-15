#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/TrafficShaping"
while read -r mod; do
  case "$mod" in
    TrafficShaping/*) src="../formal/$mod.lean" ;;
    *) src="$mod.lean" ;;
  esac
  cp "$src" "$out/$mod.lean"
done < modules.txt
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}"
while read -r mod; do
  echo "Building $mod"
  lean -j1 -o "$mod.olean" "$mod.lean" 2>&1 | tee "$out/log"
  if grep -Eq 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler|uses .sorry.' "$out/log"; then exit 1; fi
done < "$here/modules.txt"
echo 'Joint build passed.'
