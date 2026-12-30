/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerPhase

@[expose] public section

/-!
Expected explicit profit and charged losses over the finite product of bin colors.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

open Lower (avg)
namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι) (a : ℕ)

def bins := (Q.floor.image fun j => bin a (Q.h j)) ∪
  ((Q.side Q.a).image fun i => bin a (Q.s i))

abbrev Flags := ↥(Q.bins a) → Fin (2^19)
variable {a}
def draw (ha : a ∈ range mesh.N) (f : Q.Flags a) : Paint := ⟨a,ha,Saturation.Sample.color f⟩

theorem floor_mem {j : ι} (hj : j ∈ Q.floor) : bin a (Q.h j) ∈ Q.bins a :=
  mem_union_left _ (mem_image_of_mem _ hj)

theorem side_mem {i : ι} (hi : i ∈ Q.side Q.a) : bin a (Q.s i) ∈ Q.bins a :=
  mem_union_right _ (mem_image_of_mem _ hi)

theorem prob : Saturation.Sample.price (2^19) = p := by norm_num [p,Saturation.Sample.price]

variable (hp : 0 < Q.X.value Q.P.s) (ha : a ∈ range mesh.N)
include hp
theorem explicit_avg :
    p*(1-6*p)*wt Q.P Q.floor ≤ avg fun f => wt Q.P (Q.selected (Q.draw ha f)) := by
  apply Saturation.Sample.lower Q.P hp (U := Q.floor) (fun f j => (Q.draw ha f).flag (bin a (Q.h j)) ∧
    ∀ k ∈ guard a (Q.u j), ¬(Q.draw ha f).flag k)
  intro j hj
  have hh := Saturation.Sample.exclude (L := 2^19) (Q.floor_mem hj)
    (guard_outside (Q.X.pos j) (ranges (propsF hj).1).2.2.2) (guard_size a (Q.u j))
  rw [prob] at hh
  exact le_trans (by norm_num [p]) hh

theorem charged_avg :
    (avg fun f => wt Q.P (Q.charged (Q.draw ha f))) = p*wt Q.P (Q.side Q.a) := by
  let g (f : Q.Flags a) (i : ι) := (Q.draw ha f).flag (bin a (Q.s i))
  have he (i : ι) (hi : i ∈ Q.side Q.a) :
      (avg fun f => Saturation.Sample.ind (g f i)) = p :=
    (Saturation.Sample.hit (L := 2^19) (Q.side_mem (a := a) hi)).trans prob
  exact le_antisymm (Saturation.Sample.upper Q.P hp g (fun i hi => (he i hi).le))
    (Saturation.Sample.lower Q.P hp g (fun i hi => (he i hi).ge))

theorem border_avg :
    (avg fun f => wt Q.P (Q.border (Q.draw ha f))) ≤ p*wt Q.P (Q.outside a) := by
  simp only [Q.distant]
  apply Saturation.Sample.upper Q.P hp (U := Q.outside a) (fun f i => Q.lost (Q.draw ha f) i)
  intro i _
  by_cases h : loPhase (Q.s i) = a
  · have hh : hiPhase (Q.s i) ≠ a := fun e => phases _ (h.trans e.symm)
    simp only [lost,draw,hh,h,true_and,false_and,or_false]
    exact (Saturation.Sample.at_most _).trans_eq prob
  · simp only [lost,draw,h,false_and,false_or]
    refine le_trans (Saturation.Sample.mono (h := fun f : Q.Flags a =>
      Saturation.Sample.ind (Saturation.Sample.color f (bin a (Q.s i)+1))) ?_) ((Saturation.Sample.at_most _).trans_eq prob)
    intro f
    by_cases he : hiPhase (Q.s i) = a
    · simp [he]
    simp only [he,false_and,Saturation.Sample.ind_false not_false]
    exact Saturation.Sample.pos _

end Data
end
end SAP.Quantitative.Owner
