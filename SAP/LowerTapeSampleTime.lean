/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeSample

@[expose] public section

/-! # Multitape time for the test list at a fixed alphabet and noise level -/

namespace SAP.Lower.Tape
open Sampler Game Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem cross_time {α β γ : Type} {E : γ ↪ List Bool} {A : α ↪ List Bool} {B : β ↪ List Bool}
    {xs : γ → List α} {ys : γ → List β}
    (hx : ComputableInPolyTime xs E (encList A)) (hy : ComputableInPolyTime ys E (encList B)) :
    ComputableInPolyTime (fun z => cross (xs z) (ys z)) E (encList (encProd A B)) :=
  flatMapWithInput (f := fun z i => (ys z).map (fun j => (i,j))) hx
    (mapWith (f := fun q : α × β => (q.1,q.2)) id' (snd E A) (hy.comp (fst E A)))

theorem four_time {α : Type} (A : α ↪ List Bool) :
    ComputableInPolyTime four (encList A) (encList (fourCode A)) :=
  cross_time id' (cross_time id' (cross_time id' id'))

variable {l s : ℕ}

theorem ask_time (d : Draw (Fin l) s) (j : Fin 4) :
    ComputableInPolyTime (ask d j) (edgeCode l) encUnary := by
  have he : ComputableInPolyTime (fun p => (bitRank d j p).val) (permCode l) encUnary :=
    of_finite _
  exact unary_add' (unary_mul' (fst encUnary (permCode l)) (const _)) (he.comp (snd _ _))

theorem trial_time (d : Draw (Fin l) s) :
    ComputableInPolyTime (fun a => trial a d) (fourCode (edgeCode l)) (encList encUnary) := by
  have hu : ComputableInPolyTime (fun a : Four (Edge l) => a)
      (fourCode (edgeCode l)) (fourCode (edgeCode l)) := id'
  unfold fourCode at hu
  exact (cons _).comp (((ask_time d 0).comp hu.fst').prod ((cons _).comp
    (((ask_time d 1).comp hu.snd'.fst').prod ((cons _).comp
      (((ask_time d 2).comp hu.snd'.snd'.fst').prod ((cons _).comp
        (((ask_time d 3).comp hu.snd'.snd'.snd').prod (const []))))))))

theorem block_time (l : ℕ) :
    ComputableInPolyTime (fun z : ℕ × List (Edge l) => block z.1 z.2)
      (encProd encUnary (encList (edgeCode l))) (encList (fourCode (edgeCode l))) := by
  have hd := length_list' (snd encUnary (encList (edgeCode l)))
  have ha := (unary_pow 3).comp hd
  have he := (unary_pow 3).comp (fst encUnary (encList (edgeCode l)))
  have hn := unary_div' (unary_sub' (unary_add' he ha) (const 1)) ha
  exact flatMapWithInput (f := fun z : ℕ × List (Edge l) => fun _ : ℕ => four z.2) (range.comp hn)
    ((four_time (edgeCode l)).comp ((fst (encProd encUnary (encList (edgeCode l))) encUnary).snd'))

theorem batches_time (l : ℕ) :
    ComputableInPolyTime batches (sourceCode l) (encList (fourCode (edgeCode l))) :=
  flatMapWith (block_time l) (length_list' (flatten (edgeCode l))) id'

theorem sample_time (l s : ℕ) :
    ComputableInPolyTime (sample s) (sourceCode l) testsCode := by
  have hm := mapConst (draws l s) (f := trial) (fun d _ => trial_time d)
  have he := (flatten (encList encUnary)).comp
    ((ComputableInPolyTime.map hm).comp (batches_time l))
  simpa only [sample,List.flatMap_def] using! he

end SAP.Lower.Tape
