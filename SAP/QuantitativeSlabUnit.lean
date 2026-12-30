/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabNarrow

@[expose] public section

/-!
# Reserving one body at the far endpoint

The path is cut exactly at the task's endpoint. The remaining
part of this segment is the guard. If the segment ends before
the roof, eligibility must have ended there.
-/
namespace SAP.Quantitative.Trim.Narrow
open Finset Tiny SAP.Quantitative.Trim.Matrix
variable {ι σ W : Type} (D : Survey σ W) (X : Instance ι) (test : Test ι σ)
    (roof : ℚ) (i : ι) (v r : ℚ)

def one (a c : σ) :=
  D.states.flatMap fun b =>
    if test i (v-X.height i) a ∧ test i v b ∧ (r < roof → ¬ test i r c) then
      (D.options (v-X.height i) v a b).flatMap fun x =>
        (D.options v r b c).map fun y => Piece.mk (D.join x y) ⟨{i},fun _ => v-X.height i⟩
    else []

def unit := tabulate D (one D X test roof i v r)

variable {D X test roof i v r} {a b c : σ} {x y : W} {read : ℚ → σ}

theorem unit_sound (hr : v ≤ r) :
    Sound D X test roof (v-X.height i) r (unit D X test roof i v r) := by
  intro a c p hp
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp (mem_tabulate.mp hp).2.2
  split at h
  next hh =>
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have hu := D.valid hx
    have hw := D.valid hy
    have hb := D.glue hu hw
    have hl := sub_le_self v (X.pos i).le
    have hp : test i v (D.atHeight a c (D.join x y) v) := by
      rw [D.left hu hw le_rfl,(D.last hu).2]; exact hh.2.1
    refine ⟨hb,?_,?_⟩
    · intro _
      refine ⟨hb,?_,?_,?_,?_⟩ <;>
        simp [Survey.passes,(D.first hb).2,hp,hh.1,hr]
    · intro _ h j hj
      rw [mem_singleton.mp hj]
      exact hh.2.2 h
  next => simp at h

theorem unit_earn (hr : v ≤ r)
    (hl : test i (v-X.height i) (read (v-X.height i))) (hv : test i v (read v))
    (hf : r < roof → ¬ test i r (read r)) :
    Earn D X test (v-X.height i) r (unit D X test roof i v r) read (X.profit i) := by
  intro a c w hw hs _ he
  have hn := sub_le_self v (X.pos i).le
  obtain ⟨b,x,y,hxy,hx,hy,sx,sy⟩ := D.split hw hs hn hr
  have h₁ := (he _ le_rfl (hn.trans hr)).trans (D.first hw).2
  have h₂ := (he _ (hn.trans hr) le_rfl).trans (D.last hw).2
  have h₃ : read v = b := by rw [he _ hn hr,hxy,D.left hx hy le_rfl,(D.last hx).2]
  rw [h₁] at hl
  rw [h₂] at hf
  rw [h₃] at hv
  obtain ⟨x',hm,hp⟩ := D.realize hx sx
  obtain ⟨y',hm',hp'⟩ := D.realize hy sy
  refine ⟨⟨D.join x' y',⟨{i},fun _ => v-X.height i⟩⟩,mem_tabulate.mpr
    ⟨(D.first hw).1,(D.last hw).1,List.mem_flatMap.mpr ⟨b,(D.first hy).1,?_⟩⟩,?_⟩
  · rw [ite_eq_left ⟨hl,hv,hf⟩]
    exact List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr ⟨_,hm',rfl⟩⟩
  · simp only [Survey.score,hxy,D.add,Instance.value,sum_singleton]
    exact add_le_add_left (add_le_add hp hp') _

end SAP.Quantitative.Trim.Narrow
