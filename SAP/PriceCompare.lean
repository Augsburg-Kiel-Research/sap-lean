/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceCredit

@[expose] public section

/-! The palette sweep competes with any joint reservation and assignment
that have a mark witness and respect all simultaneous divisions. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Position.Layer (Mark)
open Tiny.Layer (Table)
open Cutoff (e η n)
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r p : ℚ) (t l u : ℕ) (H : Table ι)
    [Fintype ι] [DecidableEq ι] {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {s : Finset ι}

theorem booking {t : ℕ} {p : ℚ} (hv : ∀ i ∈ s, ∃ b : Bundle t, Big X y D a p i b) :
    ∃ d : ι → Option (Bundle t), Cells.assigned d = s ∧
      ∀ i, ∀ b ∈ d i, Big X y D a p i b := by
  let d (i : ι) := if hi : i ∈ s then some (hv i hi).choose else none
  refine ⟨d,?_,?_⟩
  · ext i
    by_cases h : i ∈ s <;> simp [Cells.assigned,d,h]
  · intro i b hb
    by_cases h : i ∈ s
    · have he : (hv i h).choose = b := by simpa [d,h] using hb
      exact he ▸ (hv i h).choose_spec
    · simp [d,h] at hb



theorem compare (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity)
    (hy : X.Fits s y) (js : List (Mark ι)) (ho : (program T r p t l u H).ordered js)
    (hv : ∀ i ∈ s, (∃ b : Bundle t, Big X y D a p i b) ∨ ∃ c : Place t, Little X y D a p i c)
    (offer : ∀ i ∈ s, ∀ c, Access X y D a p i (index t c) →
      (program T r p t l u H).offered js i c) :
    let b := solve T r p t hp hr l u H
    let M := program T r p t l u H
    M.prize none js + factor*X.value s ≤
      M.prize none b.route + X.value (Cells.assigned b.bundle) + X.value (Cells.assigned b.cell) := by
  classical
  let M := program T r p t l u H
  let B := bundles p t X
  let W := s.filter fun i => ∃ c : Bundle t, Big X y D a p i c
  let U := s.filter fun i => ¬∃ c : Bundle t, Big X y D a p i c
  have he : X.value W + X.value U = X.value s := sum_filter_add_sum_filter_not _ _ _
  obtain ⟨d,hd,hbook⟩ := booking (s := W) (p := p) (t := t) (X := X) (y := y) (D := D) (a := a)
    (fun _ hi => (mem_filter.mp hi).2)
  have mem (i) (v) (hb : v ∈ d i) : i ∈ W := hd ▸ (assigned_iff d i).mpr ⟨v,hb⟩
  have sub (i) (v) (hb : v ∈ d i) := (mem_filter.mp (mem i v hb)).1
  have reservation : M.Reservation (board T p t) B js d := by
    constructor
    · exact fun i v hb => (choice p t X i v).mpr (hbook i v hb).fit
    · intro i c hc
      cases h : d i with
      | none => simp [h,Bundles.takes] at hc
      | some v =>
        rw [Bundles.takes,h] at hc
        exact offer _ (sub i v h) c ((hbook i v h).access hp (of_decide_eq_true hc))
    · intro i j hne hm c hi hj
      cases hi' : d i with
      | none => simp [hi',Bundles.takes] at hi
      | some v =>
        cases hj' : d j with
        | none => simp [hj',Bundles.takes] at hj
        | some w =>
          rw [Bundles.takes,hi'] at hi
          rw [Bundles.takes,hj'] at hj
          exact (hbook i v hi').separate (u := index t c) (of_decide_eq_true hi)
            (hbook j w hj') (of_decide_eq_true hj) hp hy (sub i v hi') (sub j w hj') hne hm
  have Hlit (i) (hi : i ∈ U) : ∃ c, Little X y D a p i (index t c) ∧ True := by
    obtain ⟨hl,hn⟩ := mem_filter.mp hi
    obtain ⟨v,hv⟩ := (hv i hl).resolve_left hn
    obtain ⟨c,rfl⟩ := (index t).surjective v
    exact ⟨c,hv,trivial⟩
  have small : U ⊆ s := filter_subset _ _
  obtain ⟨x,F,hx,support⟩ := assign hp (hy.restrict small) (index t) (fun _ _ => True) Hlit
  have vacant (i c) (h : 0 < x i c) : M.vacantCell (board T p t) B js d i c := by
    obtain ⟨hi,hc,_⟩ := support _ _ h
    have no : i ∉ W := fun hw => (mem_filter.mp hi).2 (mem_filter.mp hw).2
    have hn : d i = none := by
      cases hi' : d i
      · rfl
      · exact False.elim (no (mem i _ hi'))
    refine ⟨offer _ (small hi) _ hc.access,hn,?_⟩
    intro j hj hm
    cases hj' : d j with
    | none => simp [hj',Bundles.takes] at hj
    | some w =>
      rw [Bundles.takes,hj'] at hj
      exact hc.separate (hbook j w hj') (of_decide_eq_true hj) hp hy (small hi)
        (sub j w hj') (fun he => no (he ▸ mem j w hj')) hm
  have cmp := (M.joint_spec (board T p t) B (geometry T t hp hr) η
    (by norm_num [η,e,n]) (by norm_num [η,e,n])).2 js ho d reservation x F vacant
  apply le_trans _ cmp
  rw [hd,hx,← he,mul_add,← mul_assoc (1-11*η)]
  change M.prize none js + _ ≤ _
  rw [← add_assoc]
  exact add_le_add_left (add_le_add_right
    (mul_le_of_le_one_left (X.value_nonneg _) factor_le) _) _

end SAP.Quantitative.Price.Layer
