/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import SAP
meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless #[`DSA, `SAP, `SAPKB, `Lax263307, `Lax610153, `Lax610153Proofs].any
      (fun p => p.isPrefixOf mod) do continue
    if info.isUnsafe then continue
    if info.isTheorem then theorems := theorems + 1
    let deps ← collectAxioms name
    for ax in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses the nonstandard axiom {ax}"
    checked := checked + 1
  if theorems == 0 then throwError "No SAP or DSA theorem found"
  logInfo m!"Checked {checked} project declarations, including {theorems} theorems."

#print axioms SAP.Quantitative.Cutoff.solve_approx
#print axioms SAP.solve_time
#print axioms SAP.approximation
