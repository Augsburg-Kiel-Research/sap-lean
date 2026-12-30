#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Tests.lean

# An ordinary module import hides private helpers. Give the audit access
# to every proof module, including private declarations, in one Lean run.
{
  sed '/^module$/q' Audit.lean
  for file in DSA/*.lean SAP/*.lean SAPKB/*.lean Lax263307/*.lean Lax610153/*.lean Lax610153Proofs/*.lean; do
    name=${file/\//.}
    printf 'import all %s\n' "${name%.lean}"
  done
  sed '1,/^module$/d' Audit.lean
} | lake env lean --stdin

# Include private declarations from the imported Unique Games proof as well.
{
  sed '/^module$/q' AuditGames.lean
  shopt -s globstar
  for file in OAI/**/*.lean SAP/Lower*.lean SAPUG.lean; do
    name=${file%.lean}
    printf 'import all %s\n' "${name//\//.}"
  done
  sed '1,/^module$/d' AuditGames.lean
} | lake env lean --stdin

# The four comparison targets and all private helpers in Solution.
lake env lean AuditSolution.lean
