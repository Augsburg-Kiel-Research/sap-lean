/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerFloorLoad

@[expose] public section

/-!
On the ceiling, process the requests crossing the first slot of their obstruction before requests that start later.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}

structure LocalCeiling (E : Event Q c) (i : ι) : Prop where
  rise : E.Rise i
  large : E.Large i
  eq : E.target i = E.w i

def priority (E : Event Q c) (i : ι) : ℚ :=
  if E.L.l i ≤ E.L.l (Q.wall c i) then -1/E.w i
    else ↑(E.L.l i - E.L.l (Q.wall c i))

namespace LocalCeiling
variable (h : E.LocalCeiling i)

theorem small (h : E.LocalCeiling i) : i ∈ Q.S := (Data.hard_case h.rise.1).small
theorem pos (h : E.LocalCeiling i) : 0 < E.w i := Data.M_pos h.small E.floor
theorem tall (h : E.LocalCeiling i) : Q.wall c i ∈ Q.H := (Data.hard_case h.rise.1).high.1
theorem last (h : E.LocalCeiling i) : E.L.atTime (Q.wall c i) (E.L.r i) :=
  (E.L.reverse _ _).mp h.rise.2.1.right.1

include h in
theorem common (hj : E.LocalCeiling j) (hm : E.Near i j) :
    Q.wall c i = Q.wall c j := (hm.same h.large hj.large h.rise.1 hj.rise.1 E.L h.rise.2.1).2.2

include h in
theorem early (hi : E.L.l i ≤ E.L.l (Q.wall c i)) (hj : E.LocalCeiling j)
    (hm : E.Near i j) (hp : E.priority j ≤ E.priority i) :
    E.L.l j ≤ E.L.l (Q.wall c i) ∧ E.w j ≤ E.w i := by
  rw [priority,priority,ite_eq_left hi,← h.common hj hm] at hp
  split at hp
  · rename_i he
    rw [div_le_div_iff₀ hj.pos h.pos] at hp
    exact ⟨he,by linarith only [hp]⟩
  rename_i he
  have hn : (0:ℚ) < ↑(E.L.l j - E.L.l (Q.wall c i)) := by
    exact_mod_cast sub_pos.mpr (lt_of_not_ge he)
  exact ((div_neg_of_neg_of_pos (by norm_num : (-1:ℚ) < 0) h.pos).not_ge (hn.le.trans hp)).elim

include h in
theorem late (hi : ¬ E.L.l i ≤ E.L.l (Q.wall c i)) (hj : E.LocalCeiling j)
    (hm : E.Near i j) (hp : E.priority j ≤ E.priority i) : E.L.atTime j (E.L.l i) := by
  refine ⟨?_,((E.L.meets _ _).mp hm.meet).1⟩
  rw [priority,priority,ite_eq_right hi,← h.common hj hm] at hp
  split at hp
  · rename_i he
    exact he.trans (le_of_not_ge hi)
  have he : E.L.l j - E.L.l (Q.wall c i) ≤ E.L.l i - E.L.l (Q.wall c i) := by exact_mod_cast hp
  omega

include h in
theorem before (hi : E.L.l i ≤ E.L.l (Q.wall c i)) :
    ∃ p ≤ E.L.l (Q.wall c i), E.L.atTime i p ∧ Q.Probe E.L p (E.w i) := by
  rcases Q.M_witness E.kept i with he|⟨A,j,⟨ha,hj,hm,hn,hp⟩,he⟩
  · exact ((h.large.small h.rise.1).ne he).elim
  obtain ⟨t,hi',ha',hj'⟩ := E.L.triple hm hn (Q.X.meet_symm hp.1)
  rcases le_total t (E.L.l (Q.wall c i)) with ht|ht
  · have hh : Q.PairAt E.kept E.L t A j := ⟨ha,hj,hp,ha',hj'⟩
    exact ⟨t,ht,hi',(hh.probe E.floor).increase he.le⟩
  have e := Data.unique ha h.tall (ha'.meet (show E.L.atTime (Q.wall c i) t from
    ⟨ht,hi'.2.trans h.last.2⟩))
  subst A
  have hh : Q.PairAt E.kept E.L (E.L.l (Q.wall c i)) (Q.wall c i) j :=
    ⟨ha,hj,hp,E.L.left _,Data.marked hj ha h.rise.2.2.1 hp⟩
  exact ⟨_,le_rfl,⟨hi,h.last.1⟩,(hh.probe E.floor).increase he.le⟩

end LocalCeiling

end Event
end
end SAP.Quantitative.Owner
