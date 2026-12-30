/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionCredit

@[expose] public section

/-! All selected explicit tasks can reserve their entire bundles while
the small tasks keep their fractional cells. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny.Layer (Table room contained clean within_cut)
open Quantitative.Cutoff (e η n σ)
open Tiny (group)

variable {ι : Type} {P : Classes ι} {m : ℕ} (T : Schedule P.X m)
    {a : ℕ} {g : ℤ} {z : ι → Choice} {y : ι → ℝ} {D : ι → Bool} {A : Plan}
    [DecidableEq ι] [Fintype ι] {l u : ℕ} (H : Table ι)
    {V : Finset ι}

def Eligible (P : Classes ι) (V : Finset ι) (A : Plan) (y : ι → ℝ) (D : ι → Bool) :=
  ∀ i ∈ V, i ∈ P.S ∨ Visible A P y D i

omit [DecidableEq ι] [Fintype ι] in
theorem Eligible.sub (hv : Eligible P V A y D) : V ⊆ P.near := by
  intro i hi
  rcases hv i hi with h|h
  · exact (mem_filter.mp h).1
  · exact (mem_filter.mp h.neighbor).1

def names (P : Classes ι) (T : Schedule P.X m) (a : ℕ) (g : ℤ)
    (l u : ℕ) (z : ι → Choice) :=
  enumerate T z ((current P a g).filter (contained T l u))

omit [Fintype ι] in
theorem offer (hy : P.X.Fits P.s y) (hs : V ⊆ P.near)
    (hlc : clean P T l) (huc : clean P T u)
    {i : ι} (hi : i ∈ (tasks P V a g).filter (contained T l u))
    {c : Fin (palette P.r a g).card} (hfit : FitsPath P z i (index P.r a g c).val) :
    (program T P.r a g l u H).offered (names P T a g l u z) i c := by
  let M := program T P.r a g l u H
  obtain ⟨hit,hcontained⟩ := mem_filter.mp hi
  have hn := hs (mem_filter.mp (mem_filter.mp hit).1).1
  have hrest := Classes.mem_rest (mem_filter.mp (mem_filter.mp hn).1).1
  refine ⟨decide_eq_true ⟨hcontained,hrest.2⟩,?_,?_⟩
  · obtain ⟨j,hj,hg⟩ := (active hy hs hit).1
    obtain ⟨hH,hm⟩ := mem_filter.mp hj
    have hjs : j ∈ (current P a g).filter (contained T l u) := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hH,((active hy hs hit).2 _ hj).1,hg⟩,within_cut hlc huc hcontained hH hm⟩
    exact ⟨(j,z j),(listed T z _ _).mpr ⟨hjs,rfl⟩,(M.hits_iff i _).mpr hm⟩
  · intro j hj hm
    obtain ⟨h,hz⟩ := (listed T z _ j).mp hj
    have hH := (mem_filter.mp (mem_filter.mp h).1).1
    have h' := hfit.2.2 j.1 (mem_filter.mpr ⟨hH,(M.hits_iff i j).mp hm⟩)
    change decide (grid.right (index P.r a g c).val.2 ≤
      side P.X j (index P.r a g c).val.1) = true
    apply decide_eq_true
    rw [side,hz]
    exact h'

theorem booking {t : Finset ι} (hy : P.X.Fits P.s y) (hs : Sides P y D)
    (hv : ∀ i ∈ t, Visible A P y D i) :
    ∃ d : ι → Option Span, assigned d = t ∧ ∀ i, ∀ b ∈ d i, Booked A P y i b := by
  let d (i : ι) := if hi : i ∈ t then some ((hv i hi).book hy hs).choose else none
  refine ⟨d,?_,?_⟩
  · ext i
    by_cases h : i ∈ t <;> simp [assigned,d,h]
  · intro i b hb
    by_cases h : i ∈ t
    · have he : ((hv i h).book hy hs).choose = b := by simpa [d,h] using hb
      exact he ▸ ((hv i h).book hy hs).choose_spec
    · simp [d,h] at hb

theorem factor_le : factor ≤ 1 := by norm_num [factor,mass,e,η,n]

theorem compare (hy : P.X.Fits P.s y) (ht : P.τ = σ)
    (hz : Divided P z y) (hs : Sides P y D) (hv : Eligible P V A y D)
    (ha : a ∈ range n) (hr : 2*P.r ≤ P.X.capacity) (hlc : clean P T l) (huc : clean P T u)
    (ho : (program T P.r a g l u H).ordered (names P T a g l u z)) :
    let b := solve T P.r a g A hr l u H
    let M := program T P.r a g l u H
    M.prize none (names P T a g l u z) +
      factor * P.X.value ((tasks P V a g).filter (contained T l u)) ≤
      M.prize none b.route + P.X.value (assigned b.bundle) + P.X.value (assigned b.cell) := by
  let M := program T P.r a g l u H
  let js := names P T a g l u z
  let B := bundles P.r a g A P.X
  let W := (tasks P V a g).filter (contained T l u)
  let t := W.filter (· ∈ P.S)
  let U := W.filter (· ∉ P.S)
  have he : P.X.value t + P.X.value U = P.X.value W := sum_filter_add_sum_filter_not _ _ _
  have visible (i) (hi : i ∈ U) : Visible A P y D i :=
    (hv i (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1).1).resolve_left
      (mem_filter.mp hi).2
  obtain ⟨d,hd,hbook⟩ := booking hy hs visible
  have mem (i) (b) (hb : b ∈ d i) : i ∈ U := hd ▸ (assigned_iff d i).mpr ⟨b,hb⟩
  have hfit (i) (b) (hb : b ∈ d i) (p) (hp : hit A b p) := (hbook i b hb).path hy hz hs
    (visible i (mem i b hb)).edge hp
  have reservation : M.Reservation (board T P.r a g A) B js d := by
    constructor
    · intro i b hb
      obtain ⟨hi,hg⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp (mem i b hb)).1).1
      have hv (p) (hp : hit A b p) : p ∈ palette P.r a g := by
        rw [← hg]
        exact Position.listed ha (mem_filter.mp hi).2 (hfit i b hb p hp)
      have h := hbook i b hb
      exact (choice _ _ _ _ _ _ _).mpr ⟨hv _ h.ends.1,hv _ h.ends.2,h.enclosure.fit⟩
    · intro i c hc
      cases h : d i with
      | none => simp [h,Bundles.takes] at hc
      | some b =>
        rw [Bundles.takes,h] at hc
        have hp : hit A b (index P.r a g c).val := of_decide_eq_true hc
        exact offer T H hy hv.sub hlc huc (mem_filter.mp (mem i b h)).1 (hfit i b h _ hp)
    · intro i j hne hm c hi hj
      cases hi' : d i with
      | none => simp [hi',Bundles.takes] at hi
      | some b =>
        cases hj' : d j with
        | none => simp [hj',Bundles.takes] at hj
        | some b' =>
          rw [Bundles.takes,hi'] at hi
          rw [Bundles.takes,hj'] at hj
          exact (hbook i b hi').separate (p := (index P.r a g c).val)
            (hbook j b' hj') hy hne hm (of_decide_eq_true hi) (of_decide_eq_true hj)
  have sub : t ⊆ tasks P P.S a g := by
    intro i hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    obtain ⟨hk,hg⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,(mem_filter.mp hk).2⟩,hg⟩
  obtain ⟨x,F,hx,support⟩ := one_group A hy ht hz hs ha t sub
  have free (i c) (h : 0 < x i (index P.r a g c)) : M.vacantCell (board T P.r a g A) B js d i c := by
    obtain ⟨hi,hu,hp⟩ := support i _ h
    obtain ⟨hi,his⟩ := mem_filter.mp hi
    refine ⟨offer T H hy hv.sub hlc huc hi hp,?_,?_⟩
    · cases h : d i with
      | none => rfl
      | some b => exact ((mem_filter.mp (mem i b h)).2 his).elim
    · intro j hj hm
      cases h : d j with
      | none => simp [h,Bundles.takes] at hj
      | some b =>
        rw [Bundles.takes,h] at hj
        exact (hbook j b h).clear hy his hu hm (of_decide_eq_true hj)
  obtain ⟨F',heq⟩ := convert T P.r a g A F
  have cmp := (M.joint_spec (board T P.r a g A) B (geometry _ _ _ _ _ hr) η
    (by norm_num [η,e,n]) (by norm_num [η,e,n])).2 js ho d reservation _ F' free
  rw [← heq,hx,hd,← mul_assoc (1-11*η)] at cmp
  apply le_trans _ cmp
  change M.prize none js + factor*P.X.value W ≤
    M.prize none js + P.X.value U + factor*P.X.value t
  rw [← he,mul_add]
  linarith only [mul_le_mul_of_nonneg_right factor_le (P.X.value_nonneg U)]

end SAP.Position.Layer
