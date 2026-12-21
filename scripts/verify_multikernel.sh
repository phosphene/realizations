#!/usr/bin/env bash
set -euo pipefail

# Independent 6-Kernel Replay Gate for phosphene/realizations
# Exports the exact transitive dependency closure of all 11 frozen contracts in
# `Verify.Solution` via `leanexport` and replays the NDJSON export through all 6
# kernels bundled with Lean v4.36.0 (`lake check --paranoid`):
#   1. Lean default kernel (`leanchecker`)
#   2. Lean paranoid kernel (`leanchecker-paranoid`)
#   3. `lean4lean` (Lean-in-Lean independent kernel)
#   4. `nanoda` (Rust independent kernel)
#   5. `con-leche` (verified independent kernel)
#   6. `con-ron` (verified independent kernel)
#
# Usage:
#   ./scripts/verify_multikernel.sh              # Sandboxed via bwrap (Linux / CI)
#   ./scripts/verify_multikernel.sh --no-sandbox # Local macOS (bwrap is Linux-only)

NO_SANDBOX=0
if [[ "${1:-}" == "--no-sandbox" ]]; then
  NO_SANDBOX=1
fi

EXPORT_FILE="$(mktemp "${TMPDIR:-/tmp}/realizations-solution.XXXXXX.ndjson")"
trap 'rm -f "$EXPORT_FILE"' EXIT

echo "=== Exporting transitive closure of all 14 frozen contracts in Verify.Solution ==="
lake env leanexport Verify.Solution -- \
  Verify.Solution.syntheticDualitySolution \
  Verify.Solution.syntheticPlayfairSolution \
  Verify.Solution.dualDesarguesSolution \
  Verify.Solution.f2ProjectivePlaneSolution \
  Verify.Solution.f3ProjectivePlaneSolution \
  Verify.Solution.f5ProjectivePlaneSolution \
  Verify.Solution.rawPointCoordinatesObstructionSolution \
  Verify.Solution.fanoIndependenceSolution \
  Verify.Solution.desarguesUniversalSolution \
  Verify.Solution.pappusUniversalSolution \
  Verify.Solution.pappusF3WitnessSolution \
  Verify.Solution.conicIdealTrichotomySolution \
  Verify.Solution.fanoCardinalitySolution \
  Verify.Solution.affineParallelismSolution \
  > "$EXPORT_FILE"

echo "Exported $(wc -l < "$EXPORT_FILE" | tr -d ' ') NDJSON lines ($(wc -c < "$EXPORT_FILE" | tr -d ' ') bytes)."

echo "=== Replaying NDJSON export across all 6 bundled independent kernels ==="
if [[ "$NO_SANDBOX" -eq 1 ]]; then
  lake check --from-export="$EXPORT_FILE" --paranoid --inadvisably-no-sandbox
else
  lake check --from-export="$EXPORT_FILE" --paranoid
fi

echo "=== Running direct .olean replay on Verify.Solution ==="
lake env leanchecker -v Verify.Solution

echo "=== ALL 6 INDEPENDENT KERNELS ACCEPTED VERIFY.SOLUTION CLEANLY ==="
