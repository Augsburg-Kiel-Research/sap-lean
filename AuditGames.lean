/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

import SAPUG
meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut modules : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`OAI).isPrefixOf mod || mod == `SAPUG || mod.toString.startsWith "SAP.Lower" do continue
    if info.isUnsafe then continue
    modules := modules.insert mod
    if info.isTheorem then theorems := theorems + 1
    let deps ← collectAxioms name
    for ax in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses the nonstandard axiom {ax}"
    checked := checked + 1
  let upstream := env.header.moduleNames.filter fun n => (`OAI).isPrefixOf n
  let lower := env.header.moduleNames.filter fun n => n.toString.startsWith "SAP.Lower"
  unless upstream.size == 472 do throwError "Wrong source module count: {upstream.size}"
  unless modules.contains `SAPUG do throwError "Missing SAPUG"
  logInfo m!"Imported {upstream.size} OAI modules, {lower.size} SAP.Lower modules, and SAPUG."
  logInfo m!"Checked {checked} declarations, including {theorems} theorems."
#print axioms OAI.UniqueGamesTheorem.theorem11
#print axioms SAP.Lower.binary_gap
#print axioms SAP.Lower.np_hard
#print axioms SAP.Lower.np_hard_168
#print axioms SAP.Lower.P_eq_NP_of_approx
#print axioms SAP.inapproximability
