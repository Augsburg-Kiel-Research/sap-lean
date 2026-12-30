/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionLayer

@[expose] public section

/-! Reconstruction in the two-band recursion. Each table entry lies
in its time interval and leaves all lower palettes unobstructed. -/
namespace SAP.Position.Layer
open Tiny.Layer (Table room contained separate different join)
open Cells Finset

section
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ) (A : Plan)

def middle (A : Plan) (r : ℚ) (a : ℕ) (g : ℤ) (X : Instance ι) (i : ι) (z : ℚ) :=
  guard A r a g ≤ z ∧ z + X.height i ≤ X.capacity - guard A r a g

structure Stored (l u : ℕ) (b : Answer ι) : Prop where
  valid : X.Valid b
  range : ∀ i ∈ b.tasks, contained T l u i
  safe : ∀ i ∈ b.tasks, middle A r a g X i (b.addr i)

def bottom (X : Instance ι) (j : Mark ι) := grid.split (room X j.1) j.2

structure Stack (l u : ℕ) (js : List (Mark ι)) (b : Answer ι) : Prop
    extends Stored T r a g A l u b where
  marks : ∀ j ∈ js, j.1 ∈ b.tasks
  kinds : ∀ i ∈ b.tasks, (∃ j ∈ js, j.1 = i ∧ b.addr i = bottom X j) ∨
    ((∀ j ∈ js, ¬ X.Meet i j.1) ∧ middle A r a (g+1) X i (b.addr i))

variable {T r a g A} {l t u : ℕ} {i j : ι} {b c : Answer ι}

theorem middle_mono {z : ℚ} (h : middle A r a (g+1) X i z) : middle A r a g X i z :=
  ⟨(guard_mono _ _ _ _).trans h.1,h.2.trans (sub_le_sub_left (guard_mono _ _ _ _) _)⟩

variable [DecidableEq ι]

theorem join_spec (hb : Stored T r a g A l t b) (hc : Stored T r a g A t u c)
    (hl : l ≤ t) (ht : t ≤ u) :
    Stored T r a g A l u (join b c) ∧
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
    (hb : Stack T r a g A l t js b) (hc : Stack T r a g A t u ks c)
    (hl : l ≤ t) (ht : t ≤ u) :
    Stack T r a g A l u (js++ks) (join b c) ∧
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

def item (X : Instance ι) (j : Mark ι) : Answer ι := ⟨{j.1},fun _ => bottom X j⟩

omit [DecidableEq ι] in
theorem single {j : Mark ι} (h : fits T r a g l u j) :
    Stack T r a g A (T.first j.1) (T.last j.1+1) [j] (item X j) := by
  obtain ⟨_,hs,_,hg,hfit⟩ := h
  have hn := div_nonneg (mul_nonneg grid.pos.le hs.le) (by norm_num : (0:ℚ) ≤ 2)
  have hv : X.Valid (item X j) := by
    constructor
    · exact fun _ _ => Rat.cast_nonneg.mpr (hn.trans hfit.1)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      have hh := hn.trans hfit.2
      have hu : bottom X j + X.height j.1 ≤ X.capacity := by
        unfold bottom
        unfold room at hh ⊢
        linarith
      exact_mod_cast hu
    · intro i hi t ht ne
      exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp ht).symm)).elim
  refine ⟨⟨hv,?_,?_⟩,by simp [item],?_⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨le_rfl,Nat.lt_succ_self _⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    have hw := guard_mark A r a hs
    rw [hg] at hw
    refine ⟨hw.trans hfit.1,?_⟩
    have hh := hw.trans hfit.2
    change bottom X j + X.height j.1 ≤ _
    unfold bottom room at hh ⊢
    linarith
  · intro i hi
    exact .inl ⟨j,List.mem_cons_self,(mem_singleton.mp hi).symm,rfl⟩

end
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ) (A : Plan)
    [DecidableEq ι] (l u : ℕ) (H : Table ι)

def weave : Option (Mark ι) → List (Mark ι) → Answer ι
  | p,[] => H (left T l p) u
  | p,j::js =>
    join (H (left T l p) (T.first j.1))
      (join (item X j) (weave (some j) js))

def Higher := ∀ l' u' : ℕ, l' ≤ u' → u' ≤ m → Stored T r a (g+1) A l' u' (H l' u')

omit [DecidableEq ι] in
theorem empty (hh : Higher T r a g A H) (hl : l ≤ u) (hu : u ≤ m) :
    Stack T r a g A l u [] (H l u) := by
  have h := hh _ _ hl hu
  refine ⟨⟨h.valid,h.range,fun i hi => middle_mono (h.safe i hi)⟩,by simp,?_⟩
  exact fun i hi => .inr ⟨by simp,h.safe _ hi⟩

theorem weave_spec (hh : Higher T r a g A H) (hu : u ≤ m) (p : Option (Mark ι))
    (js : List (Mark ι)) (hp : left T l p ≤ u)
    (ho : (program T r a g l u H).ordered js)
    (hfirst : ∀ j ∈ js, left T l p ≤ T.first j.1) :
    Stack T r a g A (left T l p) u js (weave T l u H p js) ∧
      X.value (weave T l u H p js).tasks = (program T r a g l u H).prize p js := by
  induction js generalizing p with
  | nil => exact ⟨empty T r a g A _ _ H hh hp hu,rfl⟩
  | cons j js ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho.2
    have hj : fits T r a g l u j := of_decide_eq_true (ho.1 _ List.mem_cons_self)
    have h₁ := hfirst _ List.mem_cons_self
    have h₂ : T.first j.1 ≤ T.last j.1+1 := (T.length _).trans (Nat.le_succ _)
    have h₃ : T.last j.1+1 ≤ u := hj.1.2
    obtain ⟨hs,hv⟩ := ih (some j) h₃
      ⟨fun _ h => ho.1 _ (List.mem_cons_of_mem _ h),hb⟩ ha
    obtain ⟨hs',hv'⟩ := stack_join (single hj) hs h₂ h₃
    obtain ⟨hs'',hv''⟩ := stack_join (empty T r a g A _ _ H hh h₁ ((h₂.trans h₃).trans hu))
      hs' h₁ (h₂.trans h₃)
    refine ⟨hs'',?_⟩
    rw [weave,hv'',hv',hv,Marks.prize]
    have hi : X.value (item X j).tasks = X.profit j.1 := by simp [item,Instance.value]
    rw [hi,← add_assoc]
    rfl

end SAP.Position.Layer
