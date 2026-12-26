#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake --wfail build QParity.TwoInputs
fixture=$(mktemp "${TMPDIR:-/tmp}/qparity-fixtures.XXXXXX")
trap 'rm -f "$fixture"' EXIT
python3 scripts/witness.py "$fixture"
lake env lean "$fixture"
printf '%s\n' 'Two-input extraction and all ten generated witnesses passed.'
