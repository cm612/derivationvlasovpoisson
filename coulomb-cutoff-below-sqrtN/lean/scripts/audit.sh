#!/usr/bin/env bash
# Check Part A: the source rule for all Lean files, then the short manuscript (rev4) and the long one (rev3).
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
python3 -I scripts/check-lean-sources.py "$PWD"
bash scripts/audit-rev4.sh
bash scripts/audit-rev3.sh
echo "audit passed"
