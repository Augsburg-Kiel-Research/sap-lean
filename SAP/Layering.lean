/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Rooted
public import SAP.Color
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Complete each bag to a clique within each strip of consecutive layers.
Order the tasks by the first occurrence of their bags from the root. -/
namespace SAP.Contact
open SimpleGraph Finset
open scoped Classical
variable {α : Type} (R : α → α → Prop) (s : Finset α)

structure Layering where
  N : Type
  finite : Finite N
  T : SimpleGraph N
  tree : T.IsTree
  bag : N → Finset α
  d : α → ℕ
  occ : ∀ i ∈ s, ∃ x, i ∈ bag x
  con : ∀ i ∈ s, (T.induce {x | i ∈ bag x}).Preconnected
  cover : ∀ i j, R i j → ∃ x, i ∈ bag x ∧ j ∈ bag x
  step : ∀ i j, R i j → d i ≤ d j + 1 ∧ d j ≤ d i + 1
  thin : ∀ x (I : Finset ℕ), ((bag x).filter (fun i => d i ∈ I)).card ≤ 3 * I.card

namespace Layering
variable {R s} (A : Layering R s)
def same (m z : ℕ) (i j : α) := (A.d i + z)/m = (A.d j + z)/m ∧
  ∃ x, i ∈ A.bag x ∧ j ∈ A.bag x

theorem tops : ∃ (top : α → A.N) (height : α → ℕ),
    (∀ i ∈ s, i ∈ A.bag (top i)) ∧ ∀ i ∈ s, ∀ j ∈ s, height i ≤ height j →
      (∃ x, i ∈ A.bag x ∧ j ∈ A.bag x) → i ∈ A.bag (top j) := by
  let _ := A.finite
  let _ := Fintype.ofFinite A.N
  obtain ⟨B⟩ := rooting A.tree
  let _ := A.tree.connected.nonempty
  have pick (i : α) (hi : i ∈ s) :
      ∃ x, i ∈ A.bag x ∧ ∀ y, i ∈ A.bag y → B.d x ≤ B.d y := by
    obtain ⟨x,hx⟩ := A.occ i hi
    obtain ⟨y,hy,least⟩ := (univ.filter (fun y => i ∈ A.bag y)).exists_min_image B.d
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    exact ⟨y,(mem_filter.mp hy).2,fun z hz => least z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  choose! top mem lo using pick
  refine ⟨top,B.d ∘ top,mem,?_⟩
  rintro i hi j hj le ⟨x,hx,hy⟩
  exact (B.above (A.con i hi) (mem i hi) (lo i hi) hx).contains
    (B.above (A.con j hj) (mem j hj) (lo j hj) hy) le

theorem ties [Fintype α] (f : α → ℕ) :
    ∃ r : α → ℕ, Function.Injective r ∧ ∀ i j, r i ≤ r j → f i ≤ f j := by
  let t := Fintype.equivFin α
  let r (i : α) := f i * Fintype.card α + (t i).val
  have cmp (i j) (h : r i ≤ r j) : f i ≤ f j := by
    by_contra! h'
    have lt := Nat.mul_le_mul_right (Fintype.card α) h'
    rw [Nat.succ_mul] at lt
    unfold r at h
    have := (t j).isLt
    omega
  refine ⟨r,?_,cmp⟩
  intro i j h
  have eq := le_antisymm (cmp i j h.le) (cmp j i h.ge)
  apply t.injective
  apply Fin.ext
  unfold r at h
  rw [eq] at h
  exact Nat.add_left_cancel h

theorem order [Fintype α] (m z : ℕ) (pos : 0 < m) : ∃ r, OrderWidth (A.same m z) s r (3*m) := by
  obtain ⟨top,f,_,sub⟩ := A.tops
  obtain ⟨r,inj,le⟩ := ties f
  have up (v) (hv : v ∈ s) (i) (hi : i ∈ earlier (A.same m z) s r v) :
      i ∈ A.bag (top v) ∧ (A.d i + z)/m = (A.d v + z)/m := by
    obtain ⟨hs,⟨eq,x⟩,lt⟩ := mem_filter.mp hi
    exact ⟨sub _ hs _ hv (le _ _ lt.le) x,eq⟩
  refine ⟨r,?_,inj.injOn,?_,?_⟩
  · rintro a _ b _ ⟨e,x,h,g⟩
    exact ⟨e.symm,x,g,h⟩
  · intro v hv
    let I := (range m).image (fun i => (i + m*((A.d v+z)/m))-z)
    have small : I.card ≤ m := card_image_le.trans (card_range m).le
    have sub' : earlier (A.same m z) s r v ⊆ (A.bag (top v)).filter (fun i => A.d i ∈ I) := by
      intro i hi
      obtain ⟨hb,eq⟩ := up v hv i hi
      refine mem_filter.mpr ⟨hb,mem_image.mpr ⟨(A.d i+z)%m,?_,?_⟩⟩
      · exact mem_range.mpr (Nat.mod_lt _ pos)
      · rw [← eq,Nat.mod_add_div,Nat.add_sub_cancel]
    exact (card_le_card sub').trans ((A.thin _ _).trans (Nat.mul_le_mul_left _ small))
  · intro v hv i hi j hj _
    obtain ⟨a,b⟩ := up _ hv _ hi
    obtain ⟨c,d⟩ := up _ hv _ hj
    exact ⟨b.trans d.symm,top v,a,c⟩

end Layering
end SAP.Contact
