#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export PATH="$(cd "$src" && lean --print-prefix)/bin:$PATH"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/Edition"
cp "$src"/Edition/*.lean "$tmp/Edition/"
cp "$src/KernelAudit.lean" "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
for name in Probability Cauchy FiniteRealChain RealPointCost RealFlag RealAccountingCapstone RealBranchWeight RealAccountingJoin RealLogReport ScopedKL
do
  lean -DwarningAsError=true -o "Edition/$name.olean" "Edition/$name.lean"
done
lean --run KernelAudit.lean Edition.ScopedKL > audit.log
grep -E '^(combined|negative|complete)' audit.log
lean --run KernelAudit.lean --verify-image
