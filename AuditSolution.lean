/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

import all Solution
meta import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `Challenge then
    throwError "Solution depends on Challenge"
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `Solution do continue
    if info.isUnsafe then continue
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses the nonstandard axiom {ax}"
#print axioms SAP.Palomar.approximation
#print axioms SAP.Palomar.np_hard
#print axioms SAP.Palomar.np_hard_168
#print axioms SAP.Palomar.inapproximability
