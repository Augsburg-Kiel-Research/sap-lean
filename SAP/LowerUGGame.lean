/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGContract
public import SAP.LowerTapeArcs

@[expose] public section

/-! # The published game's permutation, edge and machine encodings -/

namespace SAP.Lower.Tape.UG
open OAI.UniqueGamesTheorem OAI.UniqueGamesTheorem.Foundations
open Target Complexity Explicit.MachineOutputContract Turing.MultiTapeTM

variable {l : ℕ}

def perm (p : PermutationTable l) : Equiv.Perm (Fin l) where
  toFun i := p.images[i]
  invFun i := p.inverseImages[i]
  left_inv := p.leftInverse
  right_inv := p.rightInverse

def game (g : Target.Instance l) :
    Game.Table g.constraints.length g.vertices g.vertices l where
  left i := g.constraints[i].source
  right i := g.constraints[i].target
  perm i := perm g.constraints[i].permutation

theorem words_eq (ws : List ℕ) : encodeWords ws = ws.flatMap word := by
  induction ws with
  | nil => rfl
  | cons n ws ih => rw [encodeWords,List.flatMap_cons,ih];rfl

theorem table_eq (p : PermutationTable l) : tableWords p = images (perm p) := by
  apply List.ext_getElem <;> simp [tableWords,images,perm]

theorem edge_eq (g : Target.Instance l) (i : Fin g.constraints.length) :
    constraintWords (g.constraints.get i) = record (arc (game g) i) := by
  rw [constraintWords,table_eq]
  rfl

theorem read_game (g : Target.Instance l) :
    organize l (parse (gameBits g)) = describe (game g) := by
  rw [gameBits,words_eq,parse_words,←organize_spec,gameWords]
  have he : g.constraints.flatMap constraintWords = (List.ofFn (arc (game g))).flatMap record := by
    conv_lhs => rw [←List.ofFn_get g.constraints]
    rw [List.ofFn_eq_map,List.ofFn_eq_map,List.flatMap_map,List.flatMap_map]
    exact List.flatMap_congr fun i _ => edge_eq g i
  rw [he]
  rfl

variable {ε δ : ℝ} (R : BinaryGapReduction ε δ)

theorem game_time : ComputableInPolyTime (fun x => describe (game (R.construct x)))
    encBits (sourceCode R.alphabet) := by
  let h : Turing.TM2ComputableInPolyTime encBits encBits (fun x => gameBits (R.construct x)) :=
    ⟨R.computation.toTM2ComputableAux,R.computation.time,R.computation.outputsFun⟩
  let : ∀ stack, Finite (h.tm.Γ stack) := R.finiteAlphabet
  have ht := (organize_time R.alphabet).comp (parse_time.comp
    (Turing.TM2ComputableInPolyTime.computableInPolyTime (encIn := encBits) (encOut := encBits) h))
  simpa only [Function.comp_def,read_game] using ht

end SAP.Lower.Tape.UG
