/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceCompare

@[expose] public section

/-! Conditions on a single layer that suffice to extend a higher table.
The same clean boundaries work at every layer. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Position (Choice)
open Position.Layer (Mark side enumerate listed profit)
open Tiny.Layer (Table room contained credit clean boundary within_cut)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (I : Invoice ι) (k : ℤ) (ks : List ℤ) (C : ℕ → Prop)
    (r p : ℚ) (t : ℕ) (y : ι → ℝ) (D : ι → Bool) (a : Bool) (z : ι → Choice)

structure Ready : Prop where
  free : k ∉ ks
  tall : ∀ j ∈ I.current k, room X j ≤ r ∧ ∀ d, margin*p ≤ side X (j,z j) d
  distinct : ∀ i ∈ I.current k, ∀ j ∈ I.current k, i ≠ j → ¬ X.Meet i j
  cuts : ∀ j ∈ I.current k, C (T.first j) ∧ C (T.last j + 1)
  avoids : ∀ j ∈ I.current k, ∀ i, I.target ks X i ≠ 0 → ¬X.Meet i j
  small : ∀ i ∈ I.tasks k, r < room X i
  fits : X.Fits (I.tasks k) y
  has : ∀ i ∈ I.tasks k, ∃ j ∈ I.current k, X.Meet i j
  inside : ∀ i ∈ I.tasks k, ∀ j ∈ I.current k, X.Meet i j →
    ∀ l u, C l → C u → contained T l u i → contained T l u j
  choices : ∀ i ∈ I.tasks k, (∃ b : Bundle t, Big X y D a p i b) ∨ ∃ c : Place t, Little X y D a p i c
  access : ∀ i ∈ I.tasks k, ∀ c : Place t, Access X y D a p i c →
    ∀ j ∈ I.current k, X.Meet i j → stop p c.2 ≤ side X (j,z j) c.1

def step (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) (H : Table ι) : Table ι :=
  fun l u => entry T r p t l u H hp hr

variable {T I k ks C r p t y D a z}
theorem Ready.propagate (h : Ready T I k ks C r p t y D a z) (hp : 0 < p)
    (hr : 2*(4*K*p) ≤ X.capacity) {H : Table ι} (hh : Higher T p H)
    (upper : I.Covers T ks C H) :
    I.Covers T (k::ks) C (step T r p t hp hr H) := by
  intro l u hle hu hlc huc
  let s := (I.current k).filter (contained T l u)
  let W := (I.tasks k).filter (contained T l u)
  let js := enumerate T z s
  let M := program T r p t l u H
  have spec (j : Mark ι) (hj : j ∈ js) :
      j.1 ∈ I.current k ∧ contained T l u j.1 ∧ j.2 = z j.1 := by
    obtain ⟨h,hz⟩ := (listed T z s j).mp hj
    obtain ⟨h,hr⟩ := mem_filter.mp h
    exact ⟨h,hr,hz⟩
  have ho : M.ordered js := by
    constructor
    · intro j hj
      obtain ⟨ht,hc,he⟩ := spec j hj
      apply decide_eq_true
      exact ⟨hc,(h.tall _ ht).1,fun d => by
        have h' := (h.tall _ ht).2 d
        rw [← he] at h'
        exact h'⟩
    · exact Position.Layer.ordered T z s fun _ hi _ hj =>
        h.distinct _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
  have hc : credit T (I.target ks X) l u + X.value s ≤ M.prize none js := by
    have hc' := prize_credit T r p t l u H (I.target ks X) C upper hu none js hlc huc
      (fun j hj => h.cuts _ (spec j hj).1) ho.2 hle
      (fun j hj => (spec j hj).2.1)
      (fun j hj => h.avoids _ (spec j hj).1)
    rw [← profit T z s]
    exact hc'
  have offer (i) (hi : i ∈ W) (c) (ha : Access X y D a p i (index t c)) : M.offered js i c := by
    obtain ⟨hit,hcontained⟩ := mem_filter.mp hi
    refine ⟨decide_eq_true ⟨hcontained,h.small i hit⟩,?_,?_⟩
    · obtain ⟨j,hj,hm⟩ := h.has i hit
      have hjs : j ∈ s := mem_filter.mpr ⟨hj,h.inside i hit j hj hm l u hlc huc hcontained⟩
      exact ⟨(j,z j),(listed T z s _).mpr ⟨hjs,rfl⟩,(M.hits_iff i _).mpr hm⟩
    · intro j hj hm
      obtain ⟨ht,_,hz⟩ := spec j hj
      apply decide_eq_true
      have he := h.access _ hit _ ha _ ht ((M.hits_iff i j).mp hm)
      rw [← hz] at he
      exact he
  have cmp := compare T r p t l u H hp hr (h.fits.restrict (filter_subset _ _)) js ho
    (fun i hi => h.choices i (mem_filter.mp hi).1) offer
  obtain ⟨_,hentry⟩ := entry_spec T r p t l u H hp hr hh hle hu
  rw [step,hentry,I.step T k ks h.free]
  exact (add_le_add_left hc _).trans cmp

end SAP.Quantitative.Price.Layer
