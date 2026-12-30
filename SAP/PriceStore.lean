/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceLayer

@[expose] public section

/-! Reconstruction in the two-band recursion. Each table entry lies
in its time interval and leaves all lower palettes unobstructed. -/
namespace SAP.Quantitative.Price.Layer
open Position.Layer (Mark left right side bottom weave item)
open Tiny.Layer (Table room contained different join)
open Cells Finset

section
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (p : ℚ)

def middle (w : ℚ) (X : Instance ι) (i : ι) (z : ℚ) :=
  w ≤ z ∧ z + X.height i ≤ X.capacity - w

structure Stored (l u : ℕ) (b : Answer ι) : Prop where
  valid : X.Valid b
  range : ∀ i ∈ b.tasks, contained T l u i
  safe : ∀ i ∈ b.tasks, middle p X i (b.addr i)

structure Stack (l u : ℕ) (js : List (Mark ι)) (b : Answer ι) : Prop
    extends Stored T (margin*p) l u b where
  marks : ∀ j ∈ js, j.1 ∈ b.tasks
  kinds : ∀ i ∈ b.tasks, (∃ j ∈ js, j.1 = i ∧ b.addr i = bottom X j) ∨
    ((∀ j ∈ js, ¬ X.Meet i j.1) ∧ middle (4*K*p) X i (b.addr i))

variable {T p} {l t u : ℕ} {i j : ι} {b c : Answer ι}

theorem middle_mono {v w : ℚ} {z : ℚ} (e : v ≤ w) (h : middle w X i z) : middle v X i z :=
  ⟨e.trans h.1,h.2.trans (sub_le_sub_left e _)⟩

variable [DecidableEq ι]

theorem join_spec (hb : Stored T p l t b) (hc : Stored T p t u c)
    (hl : l ≤ t) (ht : t ≤ u) :
    Stored T p l u (join b c) ∧
    X.value (join b c).tasks = X.value b.tasks + X.value c.tasks ∧
    (∀ i ∈ b.tasks, (join b c).addr i = b.addr i) ∧
    (∀ i ∈ c.tasks, (join b c).addr i = c.addr i) := by
  have ne (i : ι) (hi : i ∈ c.tasks) (j : ι) (hj : j ∈ b.tasks) : ¬X.Meet i j :=
    fun h => different (hb.range j hj) (hc.range i hi) (X.meet_symm h)
  have no (i : ι) (hi : i ∈ c.tasks) : i ∉ b.tasks :=
    fun h => ne i hi i h ⟨X.valid _,X.valid _⟩
  obtain ⟨hv,he⟩ := combine_valid (κ := ι) (lo := c.addr) (w := X.height) hb.valid hc.valid
    (fun i hi => ⟨i,⟨no i hi,fun j hj h => (ne i hi j hj h).elim⟩,le_rfl,le_rfl⟩)
  have left (i) (hi : i ∈ b.tasks) : (join b c).addr i = b.addr i := by simp [join,combine,hi]
  have right (i) (hi : i ∈ c.tasks) : (join b c).addr i = c.addr i := by simp [join,combine,no i hi]
  refine ⟨⟨hv,?_,?_⟩,he,left,right⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact ⟨(hb.range _ h).1,(hb.range _ h).2.trans_le ht⟩
    · exact ⟨hl.trans (hc.range _ h).1,(hc.range _ h).2⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · rw [left i h]; exact hb.safe _ h
    · rw [right i h]; exact hc.safe _ h

theorem stack_join {js ks : List (Mark ι)}
    (hb : Stack T p l t js b) (hc : Stack T p t u ks c)
    (hl : l ≤ t) (ht : t ≤ u) :
    Stack T p l u (js++ks) (join b c) ∧
      X.value (join b c).tasks = X.value b.tasks + X.value c.tasks := by
  obtain ⟨h,hv,he,hf⟩ := join_spec hb.toStored hc.toStored hl ht
  refine ⟨⟨h,?_,?_⟩,hv⟩
  · intro j hj
    exact mem_union.mpr ((List.mem_append.mp hj).imp (hb.marks j) (hc.marks j))
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [he i hi]
      rcases hb.kinds i hi with ⟨j,hj,h⟩|⟨hn,hs⟩
      · exact .inl ⟨j,List.mem_append_left _ hj,h⟩
      · refine .inr ⟨?_,hs⟩
        intro j hj
        rcases List.mem_append.mp hj with h|h
        · exact hn j h
        · exact different (hb.range _ hi) (hc.range _ (hc.marks _ h))
    · rw [hf i hi]
      rcases hc.kinds i hi with ⟨j,hj,h⟩|⟨hn,hs⟩
      · exact .inl ⟨j,List.mem_append_right _ hj,h⟩
      · refine .inr ⟨?_,hs⟩
        intro j hj
        rcases List.mem_append.mp hj with h|h
        · exact fun hm => different (hb.range _ (hb.marks _ h)) (hc.range _ hi) (X.meet_symm hm)
        · exact hn j h

omit [DecidableEq ι] in
theorem single {r : ℚ} (hp : 0 < p) {j : Mark ι} (h : fits T r p l u j) :
    Stack T p (T.first j.1) (T.last j.1+1) [j] (item X j) := by
  have hl : margin*p ≤ bottom X j := h.2.2 false
  have hh : margin*p ≤ X.capacity-X.height j.1-bottom X j := h.2.2 true
  have hn := mul_pos mp hp
  have hv : X.Valid (item X j) := by
    constructor
    · exact fun _ _ => Rat.cast_nonneg.mpr (hn.le.trans hl)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      have hu : bottom X j + X.height j.1 ≤ X.capacity := by linarith
      exact_mod_cast hu
    · intro i hi t ht ne
      exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp ht).symm)).elim
  refine ⟨⟨hv,?_,?_⟩,by simp [item],?_⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨le_rfl,Nat.lt_succ_self _⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨hl,show bottom X j + X.height j.1 ≤ X.capacity-margin*p by linarith⟩
  · intro i hi
    exact .inl ⟨j,List.mem_cons_self,(mem_singleton.mp hi).symm,rfl⟩

end
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r p : ℚ) (t : ℕ) [DecidableEq ι] (l u : ℕ) (H : Table ι)

def Higher := ∀ l' u' : ℕ, l' ≤ u' → u' ≤ m → Stored T (4*K*p) l' u' (H l' u')

omit [DecidableEq ι] in
theorem empty (hp : 0 < p) (hh : Higher T p H) (hl : l ≤ u) (hu : u ≤ m) :
    Stack T p l u [] (H l u) := by
  have h := hh _ _ hl hu
  have hm := mul_le_mul_of_nonneg_right (show margin ≤ 4*K by linarith only [msmall,kbig]) hp.le
  refine ⟨⟨h.valid,h.range,fun i hi => middle_mono hm (h.safe i hi)⟩,by simp,?_⟩
  exact fun i hi => .inr ⟨by simp,h.safe _ hi⟩

theorem weave_spec (hp' : 0 < p) (hh : Higher T p H) (hu : u ≤ m) (prev : Option (Mark ι))
    (js : List (Mark ι)) (hp : left T l prev ≤ u)
    (ho : (program T r p t l u H).ordered js)
    (hfirst : ∀ j ∈ js, left T l prev ≤ T.first j.1) :
    Stack T p (left T l prev) u js (weave T l u H prev js) ∧
      X.value (weave T l u H prev js).tasks = (program T r p t l u H).prize prev js := by
  induction js generalizing prev with
  | nil => exact ⟨empty T p _ _ H hp' hh hp hu,rfl⟩
  | cons j js ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho.2
    have hj : fits T r p l u j := of_decide_eq_true (ho.1 _ List.mem_cons_self)
    have h₁ := hfirst _ List.mem_cons_self
    have h₂ : T.first j.1 ≤ T.last j.1+1 := (T.length _).trans (Nat.le_succ _)
    have h₃ : T.last j.1+1 ≤ u := hj.1.2
    obtain ⟨hs,hv⟩ := ih (some j) h₃
      ⟨fun _ h => ho.1 _ (List.mem_cons_of_mem _ h),hb⟩ ha
    obtain ⟨hs',hv'⟩ := stack_join (single hp' hj) hs h₂ h₃
    obtain ⟨hs'',hv''⟩ := stack_join (empty T p _ _ H hp' hh h₁ ((h₂.trans h₃).trans hu))
      hs' h₁ (h₂.trans h₃)
    refine ⟨hs'',?_⟩
    rw [weave,hv'',hv',hv,Marks.prize]
    have hi : X.value (item X j).tasks = X.profit j.1 := by simp [item,Instance.value]
    rw [hi,← add_assoc]
    rfl

end SAP.Quantitative.Price.Layer
