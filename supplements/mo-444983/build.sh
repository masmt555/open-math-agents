#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
repo=$(CDPATH='' cd -- "${OMA_REPO:-$src/../..}" && pwd)
cd "${OMA_FC:-$repo/.oma/formal-conjectures}"
out=$(mktemp -d)
mkdir -p "$out/OMAStatements"
cp "$repo/statements/mo-444983.lean" "$out/OMAStatements/S_mo_444983.lean"
deps=$(lake env printenv LEAN_PATH)
compiler=$(lake env which lean)
export LEAN_PATH="$out:$deps"
"$compiler" -R "$out" -o "$out/OMAStatements/S_mo_444983.olean" "$out/OMAStatements/S_mo_444983.lean"
for module in Diagram Walk Algebra Corners Truncate Incidence Height PolynomialBridge Scalar Rect Notched Hook Families TwoNumbers TwoShape TwoResult CornerProfile Staircase TwoCounts TerminalShape HookRecognition FiveCell
do
    "$compiler" -j 1 -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
echo "Compiled all supplement modules in $out"
