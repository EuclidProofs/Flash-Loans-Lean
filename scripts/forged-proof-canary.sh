#!/usr/bin/env bash
# Canary for the CI guard itself.
#
# Plants a "proof" of a FALSE statement, added with the kernel check switched off, and
# asserts that `lake check` rejects it. `lake exe audit-axioms` cannot see this kind of
# forgery (it reads axioms from .olean files and the forged theorem uses none), which is
# why CI replays everything through the kernel.
#
# Run from the repository root on a scratch checkout: it modifies the working tree.
# Extra flags for `lake check` can be passed in LAKE_CHECK_FLAGS.
set -euo pipefail

cat > SolanaFlashGuard/Forged.lean <<'LEAN'
import Lean
import SolanaFlashGuard.Core.FixedPoint
open Lean Elab Command

/-- False: a floor-rounded fee is zero on small amounts (`feeFloor_zero_of_small`). -/
def SolanaFlashGuard.forgedClaim : Prop :=
  ∀ amount feeBps : Nat, amount > 0 → SolanaFlashGuard.Core.feeFloor amount feeBps ≥ 1

set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl { name := `SolanaFlashGuard.forged_theorem, levelParams := [], type := mkConst ``SolanaFlashGuard.forgedClaim, value := mkConst ``True.intro })
LEAN
sed -i '1i import SolanaFlashGuard.Forged' SolanaFlashGuard.lean

echo "== The forged theorem builds without error"
lake build

echo "== lake check must reject it at the kernel step"
set +e
# shellcheck disable=SC2086
lake check --json ${LAKE_CHECK_FLAGS:-} > forged-report.json 2> forged-report.err
code=$?
set -e
sed -n '/^{/,$p' forged-report.json > forged-report.clean.json
build=$(jq -r '.report.build_report.judgement' forged-report.clean.json)
kernel=$(jq -r '.report.kernel_reports["Lean default"].judgement' forged-report.clean.json)
verdict=$(jq -r '.judgement' forged-report.clean.json)
echo "exit code: $code | build: $build | kernel: $kernel | verdict: $verdict"

if [ "$code" -ne 1 ] || [ "$build" != "success" ] || [ "$kernel" != "failure" ]; then
  echo "::error::lake check did not reject the forged proof at the kernel step"
  cat forged-report.err || true
  exit 1
fi
echo "OK: the forged proof was rejected by the kernel."
