#!/usr/bin/env bash
# Verification gate: build, no sorry/admit/axiom in our sources, standard axioms only.
set -uo pipefail
cd "$(dirname "$0")/.."

fail() { echo "check.sh: FAIL: $*" >&2; exit 1; }

lake build 2>&1 | tee build.log
[ "${PIPESTATUS[0]}" -eq 0 ] || fail "lake build failed"

grep -qE "sorryAx|declaration uses ['\`]sorry['\`]" build.log && fail "sorry in the build"

# Our sources, with -- line comments and /- ... -/ block comments (incl. docstrings) removed.
hits=$(python3 - <<'PY'
import pathlib, re
out = []
for p in sorted(pathlib.Path("CALLA").rglob("*.lean")):
    s = p.read_text()
    s = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), s, flags=re.S)
    for i, line in enumerate(s.splitlines(), 1):
        code = line.split("--", 1)[0]
        if re.search(r"\b(sorry|admit|axiom)\b", code):
            out.append(f"{p}:{i}: {line.strip()}")
print("\n".join(out))
PY
)
[ -z "$hits" ] || fail "forbidden token in sources:
$hits"

# Every '#print axioms' line lists only the standard axioms.
bad=$(python3 - <<'PY'
import re
log = open("build.log").read()
ok = {"propext", "Classical.choice", "Quot.sound"}
bad = []
for name, axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, flags=re.S):
    extra = {a.strip() for a in axs.split(",") if a.strip()} - ok
    if extra:
        bad.append(f"{name}: {sorted(extra)}")
print("\n".join(bad))
PY
)
[ -z "$bad" ] || fail "non-standard axioms:
$bad"
n=$(grep -cE "depends on axioms|does not depend on any axioms" build.log)
[ "$n" -gt 0 ] || fail "no axiom report found in build log"
echo "check.sh: OK ($n audited declarations)"
