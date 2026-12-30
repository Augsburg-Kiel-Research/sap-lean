/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsQualify

@[expose] public section

/-! The exterior witnesses force all sufficiently tall obstructions to enter from the same end. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

variable {Q} {A i j k l : ι}

theorem distinct_bound (hA : A ∈ Q.H) (hj : j ∈ Q.F) (hk : k ∈ Q.F)
    (hjA : Q.X.Meet j A) (hkA : Q.X.Meet k A) (he : j ≠ k) (hm : Q.X.Meet j k) :
    Q.h j + Q.h k ≤ Q.r A := by
  have sep := (inward_fits Q.hy Q.a).sep j (propsF hj).2.2.1 k (propsF hk).2.2.1 he hm
  have hg (i : ι) (hi : i ∈ Q.F) : inward Q.X Q.y Q.a i = Q.b i := by
    rw [b,(propsF hi).2.2.2]
  rw [hg _ hj,hg _ hk] at sep
  have hr := (tall_bounds hA).2
  rcases sep with h|h
  · linarith only [h,hr.1,hr.2,(ranges hj).1,original hk hA hkA]
  · linarith only [h,hr.1,hr.2,(ranges hk).1,original hj hA hjA]

theorem off_range (hA : Q.Touch i A) (hk : k ∈ Q.F) (hp : Q.Pair A k)
    (hv : Q.r A - Q.X.height k < Q.first i) : ¬ Q.X.Meet i k :=
  fun h => not_le.mpr hv (first_le (scalar_pair ⟨hA,⟨hk,h⟩,hp⟩))

theorem outside_at (hA : Q.Touch i A) (hk : k ∈ Q.F) (hp : Q.Pair A k) (hn : ¬Q.X.Meet i k)
    (hj : Q.Sees i j) (hh : (Q.r A:ℝ) - Q.h k < Q.h j) : ¬(Q.X.Meet j A ∧ Q.X.Meet j k) := by
  rintro ⟨hjA,hjk⟩
  have ne : j ≠ k := fun he => hn (he ▸ hj.2)
  have he := distinct_bound hA.1 hj.1 hk hjA hp.1 ne hjk
  linarith only [he,hh]

def Large (Q : View ι) (i A j : ι) := Q.Sees i j ∧ Q.u j < Q.first i ∧ (Q.v A:ℝ) < Q.h j

theorem boundary (hr : 2*Q.P.r < Q.X.capacity) (hA : Q.Touch i A) (hv : Q.v A < Q.first i) :
    (∀ j, Q.Large i A j → Q.X.stop i < Q.X.stop j) ∨
    (∀ j, Q.Large i A j → Q.X.start j < Q.X.start i) := by
  have hh := first_le (scalar_tall hA)
  obtain ⟨k,hk,hp,e⟩ := (Q.v_witness A).resolve_left (fun h => not_le.mpr hv (h.symm ▸ hh))
  have hk' := off_range hA hk hp (e.trans_lt hv)
  have aux (j : ι) (hj : Q.Large i A j) :
      ∃ C, Q.X.Meet j C ∧ ¬Q.X.Meet i C ∧ ¬Q.X.Meet A C ∧
        ¬(Q.X.Meet j A ∧ Q.X.Meet j k) := by
    obtain ⟨C,hC,hc,e'⟩ := u_witness hj.1.1
    have hu : ¬ Q.X.Meet i C := by
      intro hm
      exact not_le.mpr (e'.trans_lt hj.2.1)
        (first_le (scalar_pair ⟨⟨hC,hm⟩,hj.1,hc⟩))
    have ne : A ≠ C := fun e => hu (e ▸ hA.2)
    have h := Classes.tall_separated Q.hy hr (propsH hA.1).1 (propsH hC).1 ne
    have he := hj.2.2
    rw [←e,Rat.cast_sub] at he
    exact ⟨C,hc.1,hu,h,outside_at hA hk hp hk' hj.1 he⟩
  have he := hp.1
  have ht := hA.2
  by_cases h : Q.X.start i < Q.X.stop k
  · right
    intro j hj
    obtain ⟨C,hjC,hiC,hAC,hjk⟩ := aux j hj
    have hij := hj.1.2
    have hk0 : Q.X.stop i ≤ Q.X.start k := le_of_not_gt fun e => hk' ⟨h,e⟩
    by_contra! h0
    have hc := le_of_not_gt (fun e => hiC ⟨(h0.trans_lt hjC.1),e⟩)
    have h₀ : Q.X.stop A ≤ Q.X.start C :=
      le_of_not_gt fun e => hAC ⟨(ht.2.trans_le hc).trans (Q.X.valid C),e⟩
    exact hjk ⟨⟨hij.2.trans_le (hk0.trans he.1.le),((Q.X.valid A).trans_le h₀).trans hjC.2⟩,
      ⟨(hij.2.trans_le hk0).trans (Q.X.valid k),(he.1.trans_le h₀).trans hjC.2⟩⟩
  left
  intro j hj
  obtain ⟨C,hjC,hiC,hAC,hjk⟩ := aux j hj
  have hij := hj.1.2
  have hk0 := le_of_not_gt h
  by_contra! h0
  have hc : Q.X.stop C ≤ Q.X.start i :=
    le_of_not_gt fun e => hiC ⟨e,hjC.2.trans_le h0⟩
  have h₀ : Q.X.stop C ≤ Q.X.start A :=
    le_of_not_gt fun e => hAC ⟨e,((Q.X.valid C).trans_le hc).trans ht.1⟩
  exact hjk ⟨⟨(hjC.1.trans_le h₀).trans (Q.X.valid A),he.2.trans_le (hk0.trans hij.1.le)⟩,
    ⟨(hjC.1.trans_le h₀).trans he.2,((Q.X.valid k).trans_le hk0).trans hij.1⟩⟩

theorem overlap (hr : 2*Q.P.r < Q.X.capacity) (hA : Q.Touch i A) (hv : Q.v A < Q.first i)
    (hj : Q.Large i A j) (hk : Q.Large i A k) : Q.X.Meet j k := by
  rcases boundary hr hA hv with h|h
  · exact ⟨hj.1.2.2.trans (h _ hk),hk.1.2.2.trans (h _ hj)⟩
  · exact ⟨(h _ hj).trans hk.1.2.1,(h _ hk).trans hj.1.2.1⟩

end View
end
end SAP.Quantitative.Saturation
