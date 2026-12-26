#!/bin/sh
# Compile a fresh copy of the Lean source and check what the theorems depend on.
# Needs Lean 4.19.0 on PATH, or its absolute path in LEAN. No downloads.
set -eu
case "$0" in */*) cd "${0%/*}" ;; esac
export LC_ALL=C
LEAN=${LEAN:-lean}
case "$("$LEAN" --version)" in
    *"version 4.19.0,"*) ;;
    *) echo "Use Lean 4.19.0 or set LEAN to its absolute path." >&2; exit 1 ;;
esac
# Never allowed, and commands that could change the meaning of the text or run code.
words='sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|partial|native_decide|ofReduceBool'
commands='notation|infix|infixl|infixr|postfix|prefix|syntax|macro|macro_rules|elab|elab_rules|run_cmd|initialize'
if grep -nE "(^|[^[:alnum:]_])($words)([^[:alnum:]_]|\$)|^ *(local |scoped )?($commands)([^[:alnum:]_]|\$)" \
    lean/Conjecture10.lean; then
    echo "Unexpected Lean construct." >&2; exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/lean-check.XXXXXX")
trap 'rm -f "$work/Conjecture10.lean" "$work/output"; rmdir "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp lean/Conjecture10.lean "$work/"
if ! (cd "$work" && "$LEAN" Conjecture10.lean >output 2>&1); then cat "$work/output"; exit 1; fi
cat "$work/output"
if grep -E 'warning:|error:|sorry' "$work/output"; then exit 1; fi
for name in main_theorem fixed_point_exists fixed_point_unique counts_exist counterexample \
    conjecture10_false thresholds; do
    grep -E "^'AbelianConjecture\.$name' depends on axioms: " "$work/output" |
        grep -qE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$' ||
        { echo "Unexpected or missing axiom report for $name" >&2; exit 1; }
done
echo "Lean checks passed."
