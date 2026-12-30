# Unique Games dependency

This directory contains the Lean sources needed to prove
`OAI.UniqueGamesTheorem.theorem11` from
[OpenAI math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Computability/UniqueGames).
The upstream [Apache 2.0 license](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/LICENSE)
is also the [license of this project](../LICENSE). The imported files
comprise exactly the transitive dependencies of `Theorem.lean`, including
that file. The proof uses the upstream binary formula language and
polynomial-time TM2 computation with finite stack alphabets.

The upstream snapshot targets Lean 4.34.1. All 472 modules now use Lean
4.37's module system with public imports and exposed definitions. Helpers
that occur in public definitions are visible across module boundaries.
Where formerly private names would clash, the module name distinguishes
them. The axiom audit also checks the remaining private declarations.

The files below have additional compatibility edits. In particular,
`Model.lean` uses explicit imports and retains the original definitions.
Paths are relative to `OAI/Computability/UniqueGames/`.

* `Analysis/A5FrequencyTransportLemmas.lean`
* `Analysis/AntecedentCountLemmas.lean`
* `Analysis/CompressionCountLemmas.lean`
* `Decoding/PaddedLaw.lean`
* `Foundations/Conditioning.lean`
* `Inverse/KMSAnalyticCharacterInduction.lean`
* `Inverse/KMSAnalyticHybridEnergyImageTransportLemmas.lean`
* `Inverse/KMSLowLevelLemmas.lean`
* `Machines/FinalCNFMachineLemmas.lean` (explicit 4096-entry index type)
* `Machines/MachineLogCounter.lean`
* `Machines/PoweringMachineVertex.lean` (dependent table lookup)
* `Model.lean`
* `PCP/PreprocessingInternalRows.lean` (rewrite through the row index)
* `PCP/ZigzagGraphsLemmas.lean`
* `Reduction/ActualCanonicalLemmas.lean`
* `Reduction/ActualGame.lean` (explicit result type for `explicitBodies`)
