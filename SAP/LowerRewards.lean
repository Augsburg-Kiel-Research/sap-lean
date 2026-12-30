/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerArrangement

@[expose] public section

/-! # Assigning the three available rewards to open occurrences in each test -/

namespace SAP.Lower
open Finset

private theorem color_one {ι : Type} [DecidableEq ι] (s : Finset ι) :
    ∃ c : ι → Fin 3, ∀ j < min 3 s.card, ∃ i ∈ s, (c i).val = j := by
  let e := Fintype.equivFin s
  let c (i : ι) : Fin 3 := if h : i ∈ s then ⟨(e ⟨i,h⟩).val%3,by omega⟩ else 0
  refine ⟨c,?_⟩
  intro j hj
  let k : Fin (Fintype.card s) := ⟨j,by rw [Fintype.card_coe];omega⟩
  let i := e.symm k
  refine ⟨i,i.property,?_⟩
  rw [show (c i).val = (e i).val%3 by simp [c,i.property]]
  unfold i
  rw [e.apply_symm_apply]
  exact Nat.mod_eq_of_lt (by change j < 3;omega)

theorem color_rewards {ι τ : Type} [DecidableEq ι] [DecidableEq τ] [Fintype τ]
    (s : Finset ι) (rank : ι → τ) :
    ∃ color : ι → Fin 3, reward rank s ≤ (s.image fun i => (rank i, color i)).card := by
  choose c hc using fun k => color_one (s.filter fun i => rank i = k)
  let color (i : ι) := c (rank i) i
  let w := s.image fun i => (rank i,color i)
  refine ⟨color,?_⟩
  have he := card_eq_sum_card_fiberwise
    (show Set.MapsTo Prod.fst (↑w : Set (τ × Fin 3)) (↑(univ : Finset τ) : Set τ)
      from fun _ _ => mem_univ _)
  change reward rank s ≤ w.card
  rw [he]
  refine sum_le_sum fun k _ => ?_
  let t := w.filter fun x => x.1 = k
  have hsub : range (min 3 (s.filter fun i => rank i = k).card) ⊆
      t.image (fun i => i.2.val) := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := hc k j (mem_range.mp hj)
    obtain ⟨his,hik⟩ := mem_filter.mp hi
    refine mem_image.mpr ⟨(rank i,color i),mem_filter.mpr ⟨mem_image_of_mem _ his,hik⟩,?_⟩
    change (c (rank i) i).val = j
    rwa [hik]
  exact (card_range _).symm.le.trans ((card_le_card hsub).trans card_image_le)

namespace Gadget
variable {n m P : ℕ} (G : Gadget n m P)

def test (i : Fin n) : Fin m :=
  ⟨G.rank (label i)-1,by
    have hu := G.last (label i) (mem_Icc.mpr ⟨by unfold label;omega,i.isLt⟩)
    have hm := G.four
    have hn := G.positive
    omega⟩

theorem test_eq (i : Fin n) : G.rank (label i) = label (G.test i) := by
  have hp := G.first (label i) (mem_Icc.mpr ⟨by unfold label;omega,i.isLt⟩)
  change G.rank (label i) = G.rank (label i)-1+1
  omega

namespace Runs
variable {G : Gadget n m P} (R : G.Runs)

noncomputable def opened : Finset ℕ := by
  classical
  exact (univ.filter R.free).image label

theorem winners :
    ∃ win : Fin n → Fin m × Fin 3,
      reward G.cellRank R.opened ≤ (rewards (R.core win).jobs).card := by
  obtain ⟨color,hc⟩ := color_rewards R.opened G.cellRank
  let win (i : Fin n) := (G.test i,color (label i))
  refine ⟨win,hc.trans ?_⟩
  let z := rewards (R.core win).jobs
  have hsub : (R.opened.image fun i => (G.cellRank i,color i)) ⊆
      z.image (fun j => (G.jobRank j,j.2)) := by
    classical
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    have hq' := (mem_filter.mp hq).2
    have hu : win q ∈ z := mem_pick.mpr (R.issue win (Visit.cell hq' (.reward (G.test_eq q))))
    refine mem_image.mpr ⟨win q,hu,Prod.ext ?_ rfl⟩
    apply Fin.ext
    have hl := G.cell_eq (i := label q) (mem_Icc.mpr ⟨by unfold label;omega,q.isLt⟩)
    exact (G.test_eq q).symm.trans hl.symm
  exact (card_le_card hsub).trans card_image_le

end Runs
end Gadget
end SAP.Lower
