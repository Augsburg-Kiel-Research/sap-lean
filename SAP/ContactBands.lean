/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactLarge
public import SAP.LowerGuards

@[expose] public section

/-! Compact the two bands and the large rectangles simultaneously.
All references to old addresses are part of the proof. -/
namespace SAP.Contact
open Finset Cells
variable {ι : Type} [DecidableEq ι] {X : Instance ι} {s : Finset ι}
    {y : ι → ℝ} {d r τ : ℚ} {K q : ℕ}

noncomputable def reflect (X : Instance ι) (y : ι → ℝ) (i : ι) :=
  (X.capacity:ℝ)-y i-X.height i

def flip (X : Instance ι) (z : ι → ℚ) (i : ι) := X.capacity-z i-X.height i

structure Band (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (r τ : ℚ) (K : ℕ)
    (u : Finset ι) : Prop where
  sub : u ⊆ s
  near : ∀ i ∈ u, y i+X.height i ≤ r
  tight : ∀ i ∈ u, (τ:ℝ)*(y i+X.height i) ≤ X.height i
  short : Short (edge X u y τ) K

omit [DecidableEq ι] in
theorem Band.height {u : Finset ι} (h : Band X s y r τ K u)
    (hy : X.Fits s y) {i : ι} (hi : i ∈ u) : X.height i ≤ r := by
  apply Rat.cast_le (K := ℝ) |>.mp
  linarith [h.near i hi,hy.bottom i (h.sub hi)]

omit [DecidableEq ι] in
theorem flip_valid {u : Finset ι} {z : ι → ℚ} (hz : X.Fits u (fun i => (z i:ℝ))) :
    X.Fits u (fun i => (flip X z i:ℝ)) := by
  simp only [flip,Rat.cast_sub]
  exact Lower.reflect hz

structure Listing (X : Instance ι) (b l u : Finset ι) (r : ℚ) (S G : List ℚ)
    (a : Answer ι) : Prop where
  valid : X.Valid a
  tasks : a.tasks = b ∪ l ∪ u
  large : ∀ i ∈ b, a.addr i ∈ G
  lower : ∀ i ∈ l, a.addr i ∈ S ∧ a.addr i + X.height i ≤ r
  upper : ∀ i ∈ u, flip X a.addr i ∈ S ∧ flip X a.addr i + X.height i ≤ r

/-- Combine two inward roundings with compacted large tasks. -/
theorem assemble (hy : X.Fits s y) (hr : 2*r < X.capacity) (hd : r < d) (hd' : 0 < d)
    (hq : X.capacity ≤ q*d) (ids : List ι) (all : ∀ i, i ∈ ids)
    {b l u : Finset ι} (hb : b ⊆ s) (big : ∀ i ∈ b, d ≤ X.height i)
    (ls : l ⊆ s) (us : u ⊆ s) (ln : ∀ i ∈ l, y i+X.height i ≤ r)
    (un : ∀ i ∈ u, reflect X y i+X.height i ≤ r)
    {S : List ℚ} {x z : ι → ℚ} (hx : X.Fits l (fun i => (x i:ℝ)))
    (hz : X.Fits u (fun i => (z i:ℝ)))
    (xm : ∀ i ∈ l, x i ∈ S ∧ (x i:ℝ) ≤ y i)
    (zm : ∀ i ∈ u, z i ∈ S ∧ (z i:ℝ) ≤ reflect X y i) :
    ∃ a : Answer ι, Listing X b l u r S (largeList X d ids S q) a ∧
      (∀ i ∈ l, a.addr i = x i) ∧ (∀ i ∈ u, flip X a.addr i = z i) := by
  have hy' : X.Fits s (reflect X y) := Lower.reflect hy
  obtain ⟨v,hv,vm,hf⟩ := compact ids S all (hy.restrict hb) hd' hq big
  have boundL (i) (hi : i ∈ l) : x i + X.height i ≤ r := by
    exact_mod_cast ((add_le_add_left (xm i hi).2 _).trans (ln i hi))
  have boundU (i) (hi : i ∈ u) : z i + X.height i ≤ r := by
    exact_mod_cast ((add_le_add_left (zm i hi).2 _).trans (un i hi))
  have nb (i) (hi : i ∈ l) : i ∉ b :=
    fun h => (hd.trans_le (big i h)).not_ge (by exact_mod_cast (le_add_of_nonneg_left (hy.bottom i (ls hi))).trans (ln i hi))
  have nb' (i) (hi : i ∈ u) : i ∉ b :=
    fun h => (hd.trans_le (big i h)).not_ge (by exact_mod_cast (le_add_of_nonneg_left (hy'.bottom i (us hi))).trans (un i hi))
  have nl (i) (hi : i ∈ u) : i ∉ l := by
    intro hl
    have hh := un i hi
    unfold reflect at hh
    have hh' : 2*(r:ℝ) < X.capacity := by exact_mod_cast hr
    linarith [ln i hl,X.height_pos i]
  let a : Answer ι := ⟨b,v⟩
  let a' := combine a l x
  have ha : X.Valid a' := by
    refine (combine_valid (a := a) (lo := x) (w := X.height) hv hx ?_).1
    intro i hi
    refine ⟨i,⟨nb i hi,?_⟩,le_rfl,le_rfl⟩
    intro j hj hm
    have below := inward hy (ls hi) (hb hj) hm (ln i hi) (hd.trans_le (big j hj))
    exact .inl (hf i _ (xm i hi).1 (Rat.cast_nonneg.mp (hx.bottom i hi)) _ hj
      ((add_le_add_left (xm i hi).2 _).trans below))
  have hu (i) (hi : i ∈ u) : i ∉ a'.tasks := fun h =>
    (mem_union.mp h).elim (nb' i hi) (nl i hi)
  let ans := combine a' u (flip X z)
  have valid : X.Valid ans := by
    refine (combine_valid (a := a') (lo := flip X z) (w := X.height) ha (flip_valid hz) ?_).1
    intro i hi
    refine ⟨i,⟨hu i hi,?_⟩,le_rfl,le_rfl⟩
    intro j hj hm
    right
    by_cases hj' : j ∈ b
    · have above := inward hy' (us hi) (hb hj') hm (un i hi) (hd.trans_le (big j hj'))
      have old := (zm i hi).2
      unfold reflect at old above
      have hh : (v j:ℝ) + X.height j ≤ (X.capacity:ℝ)-z i-X.height i := by
        linarith [(vm j hj').2]
      simp only [a',combine,a,ite_eq_left hj',flip]
      exact_mod_cast hh
    · have hjl := (mem_union.mp hj).resolve_left hj'
      simp only [a',combine,a,ite_eq_right hj',flip]
      linarith [boundL j hjl,boundU i hi]
  have lo (i) (hi : i ∈ l) : ans.addr i = x i := by
    simp only [ans,a',a,combine,ite_eq_left (show i ∈ b ∪ l from mem_union_right _ hi),ite_eq_right (nb i hi)]
  have up (i) (hi : i ∈ u) : flip X ans.addr i = z i := by
    simp only [ans,combine,ite_eq_right (hu i hi),flip]
    ring
  refine ⟨ans,⟨valid,rfl,?_,?_,?_⟩,lo,up⟩
  · intro j hj
    have n : j ∉ u := fun h => nb' j h hj
    simpa [ans,a',a,combine,n,hj] using (vm j hj).1
  · intro i hi
    rw [lo i hi]
    exact ⟨(xm i hi).1,boundL i hi⟩
  · intro i hi
    rw [up i hi]
    exact ⟨(zm i hi).1,boundU i hi⟩

theorem together_guard (t : ℕ) (hy : X.Fits s y) (hr : 2*r < X.capacity) (hd : r < d) (hd' : 0 < d)
    (hq : X.capacity ≤ q*d) (ht : 0 < τ) (ids : List ι) (all : ∀ i, i ∈ ids)
    {b l u : Finset ι} (hb : b ⊆ s) (big : ∀ i ∈ b, d ≤ X.height i)
    (L : Band X s y r τ K l) (U : Band X s (reflect X y) r τ K u) :
    let S := positions τ (ids.map X.height) (K+t)
    ∃ a : Answer ι, Listing X b l u r S (largeList X d ids S q) a ∧
      (∀ i ∈ l, τ*(a.addr i+X.height i) ≤ X.height i) ∧
      (∀ i ∈ u, τ*(flip X a.addr i+X.height i) ≤ X.height i) ∧
      (∀ i ∈ l, (a.addr i:ℝ) ≤ y i ∧ (0 < t → (X.height i:ℝ) ≤ y i → X.height i ≤ a.addr i)) ∧
      (∀ i ∈ u, (flip X a.addr i:ℝ) ≤ reflect X y i) := by
  have hy' : X.Fits s (reflect X y) := Lower.reflect hy
  obtain ⟨x,hx,xm,_⟩ := round_guard t (hy.restrict L.sub) ht L.tight L.short ids (fun i _ => all i)
  obtain ⟨z,hz,zm,_⟩ := round_guard t (hy'.restrict U.sub) ht U.tight U.short ids (fun i _ => all i)
  obtain ⟨ans,hans,lo,up⟩ := assemble hy hr hd hd' hq ids all hb big L.sub U.sub
    L.near U.near hx hz (fun i hi => ⟨(xm i hi).1,(xm i hi).2.1⟩)
    (fun i hi => ⟨(zm i hi).1,(zm i hi).2.1⟩)
  refine ⟨ans,hans,?_,?_,?_,?_⟩
  · intro i hi
    rw [lo i hi]
    exact_mod_cast (mul_le_mul_of_nonneg_left (add_le_add_left (xm i hi).2.1 _)
      (Rat.cast_nonneg.mpr ht.le)).trans (L.tight i hi)
  · intro i hi
    rw [up i hi]
    exact_mod_cast (mul_le_mul_of_nonneg_left (add_le_add_left (zm i hi).2.1 _)
      (Rat.cast_nonneg.mpr ht.le)).trans (U.tight i hi)
  · intro i hi
    rw [lo i hi]
    exact (xm i hi).2
  · intro i hi
    rw [up i hi]
    exact (zm i hi).2.1

theorem together_tight (hy : X.Fits s y) (hr : 2*r < X.capacity) (hd : r < d) (hd' : 0 < d)
    (hq : X.capacity ≤ q*d) (ht : 0 < τ) (ids : List ι) (all : ∀ i, i ∈ ids)
    {b l u : Finset ι} (hb : b ⊆ s) (big : ∀ i ∈ b, d ≤ X.height i)
    (L : Band X s y r τ K l) (U : Band X s (reflect X y) r τ K u) :
    let S := positions τ (ids.map X.height) K
    ∃ a : Answer ι, Listing X b l u r S (largeList X d ids S q) a ∧
      (∀ i ∈ l, τ*(a.addr i+X.height i) ≤ X.height i) ∧
      (∀ i ∈ u, τ*(flip X a.addr i+X.height i) ≤ X.height i) := by
  obtain ⟨a,ha,hl,hu,_⟩ := together_guard 0 hy hr hd hd' hq ht ids all hb big L U
  exact ⟨a,ha,hl,hu⟩

theorem together (hy : X.Fits s y) (hr : 2*r < X.capacity) (hd : r < d) (hd' : 0 < d)
    (hq : X.capacity ≤ q*d) (ht : 0 < τ) (ids : List ι) (all : ∀ i, i ∈ ids)
    {b l u : Finset ι} (hb : b ⊆ s) (big : ∀ i ∈ b, d ≤ X.height i)
    (L : Band X s y r τ K l) (U : Band X s (reflect X y) r τ K u) :
    let S := positions τ (ids.map X.height) K
    ∃ a : Answer ι, Listing X b l u r S (largeList X d ids S q) a := by
  obtain ⟨a,ha,_⟩ := together_tight hy hr hd hd' hq ht ids all hb big L U
  exact ⟨a,ha⟩

end SAP.Contact
