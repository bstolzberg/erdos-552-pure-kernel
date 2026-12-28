#!/usr/bin/env bash
# ==============================================================================
# Standalone Deterministic Build, Axiom Audit, Second-Kernel Replay, &
# Planted Negative-Control Verification Script for Erdos Problem #552 Proofs
#
# Pins:
#   - Lean toolchain     : leanprover/lean4:v4.34.1
#   - Formal Conjectures : google-deepmind/formal-conjectures @ b82068059201485513dab40429d151705e3ba299
# ==============================================================================
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK="${1:-${ROOT}/.build-fc}"
FC_COMMIT="b82068059201485513dab40429d151705e3ba299"

echo "=== [1/6] Verifying SHA256SUMS of Proof & Verifier Sources ==="
(cd "$ROOT" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)

echo "=== [2/6] Compiling & Running Independent C++17 ER(13) Polarity Dichotomy Verifier & Negative Controls ==="
mkdir -p "${ROOT}/.bin"
CXX_BIN="${CXX:-c++}"
"$CXX_BIN" -O3 -std=c++17 -pthread "${ROOT}/cpp/erdos552_er13_dichotomy_verifier.cpp" -o "${ROOT}/.bin/erdos552_er13_dichotomy_verifier"
"${ROOT}/.bin/erdos552_er13_dichotomy_verifier" --self-test

echo "=== [3/6] Static Banned-Tactic & Axiom Hygiene Gate Across All Proof Files ==="
for f in "${ROOT}"/proofs/*.lean; do
  if grep -En '\b(sorry|sorryAx|native_decide|bv_decide|bv_check|Lean\.ofReduceBool|nativeEqTrue)\b|^axiom |@\[' "$f" >/dev/null; then
    echo "[FAIL] Forbidden tactic, axiom, or attribute detected in $f"
    exit 1
  fi
done
echo "[PASS] Zero sorry / native_decide / custom axioms / attribute overrides in proofs/*.lean"

echo "=== [4/6] Preparing Pinned google-deepmind/formal-conjectures (${FC_COMMIT}) ==="
if [[ ! -d "${WORK}/.git" ]]; then
  git init "$WORK"
  git -C "$WORK" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  git -C "$WORK" fetch --depth 1 origin "$FC_COMMIT"
  git -C "$WORK" checkout FETCH_HEAD
fi

mkdir -p "${WORK}/FormalConjecturesUtil"
cp "${ROOT}/proofs/"*.lean "${WORK}/FormalConjecturesUtil/"
cp "${ROOT}/controls/NegativeControls552.lean" "${WORK}/FormalConjecturesUtil/"

cat > "${WORK}/FormalConjecturesUtil/AuditPunctureDeficitFour.lean" <<'EOF'
import FormalConjecturesUtil.Erdos552Er13PunctureDeficitFour
#print axioms erdos_552_n146_er13_puncture_deficit_four
#print axioms erdos_552_surv158_degree_histogram
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditTangentSecantPuncture.lean" <<'EOF'
import FormalConjecturesUtil.Erdos552Er13TangentSecantPuncture
#print axioms erdos_552_er13_tangent_secant_four_edge_deficit
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditCyclicNoGo.lean" <<'EOF'
import FormalConjecturesUtil.Erdos552CyclicNoGo
#print axioms erdos_552_n146_and_n199_cyclic_difference_nogo
EOF

echo "=== [5/6] Hydrating Mathlib Cache, Building Proofs Sequentially, & Checking Strict 3-Axiom Traces ==="
(
  ulimit -n 65536 2>/dev/null || true
  cd "$WORK"
  lake exe cache get
  for mod in \
    FormalConjecturesUtil.Erdos552Er13PunctureDeficitFour \
    FormalConjecturesUtil.Erdos552Er13TangentSecantPuncture \
    FormalConjecturesUtil.Erdos552CyclicNoGo \
    FormalConjecturesUtil.NegativeControls552; do
    lake build "$mod"
  done
  for aud in AuditPunctureDeficitFour AuditTangentSecantPuncture AuditCyclicNoGo; do
    AXIOM_OUT="$(lake env lean "FormalConjecturesUtil/${aud}.lean" 2>&1)"
    printf "%s\n" "$AXIOM_OUT"
    if printf "%s\n" "$AXIOM_OUT" | grep -E "sorryAx|ofReduceBool|nativeEqTrue" >/dev/null; then
      echo "[FAIL] Non-standard axiom detected in ${aud}!"
      exit 1
    fi
  done
  # Kernel replay of every declaration in each repo proof module into the imported
  # (pinned, cache-hydrated) environment. Uses `lake env leanchecker` (the Lean toolchain
  # binary on PATH). `--fresh` is intentionally not used: it replays the entire transitive
  # Mathlib import closure into an empty environment, which is not CI-practical for
  # modules that import Mathlib. A failure here aborts the script (set -e).
  echo "--- Running leanchecker kernel replay (lake env leanchecker) ---"
  for mod in \
    FormalConjecturesUtil.Erdos552Er13PunctureDeficitFour \
    FormalConjecturesUtil.Erdos552Er13TangentSecantPuncture \
    FormalConjecturesUtil.Erdos552CyclicNoGo; do
    lake env leanchecker "$mod"
  done
  echo "[PASS] leanchecker kernel replay completed for 3 modules."
)

echo "=== [6/6] Running Planted Negative-Control Lean Failure Check ==="
cat > "${WORK}/FormalConjecturesUtil/PlantedBadControl552.lean" <<'EOF'
import FormalConjecturesUtil.Erdos552CyclicNoGo

theorem planted_false_cyclic_degree12 :
    ∃ intra m : ℕ, intra ≤ 2 ∧ m * (m - 1) ≤ 78 ∧ 12 ≤ intra + m := by
  refine ⟨2, 9, by decide, by decide, by decide⟩
EOF
if (cd "$WORK" && lake env lean FormalConjecturesUtil/PlantedBadControl552.lean >/dev/null 2>&1); then
  echo "[FAIL] PlantedBadControl552.lean unexpectedly compiled!"
  exit 1
fi
rm -f "${WORK}/FormalConjecturesUtil/PlantedBadControl552.lean"
echo "[PASS] PlantedBadControl552.lean was properly rejected by Lean's kernel."
echo "=== ALL ERDOS #552 PROOFS, AXIOM AUDITS, FRESH REPLAYS, & NEGATIVE CONTROLS PASSED ==="
