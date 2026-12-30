/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTiny

@[expose] public section

/-! Reconstruction in the two-band recursion. Each table entry lies
in its time interval and leaves all lower palettes unobstructed. -/
namespace SAP.Tiny.Layer
open Cells Finset

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ)

def protects (X : Instance ι) (i : ι) (z : ℚ) (p : Place) :=
  lo X.capacity p + width p ≤ z ∨ z + X.height i ≤ lo X.capacity p

structure Stored (l u : ℕ) (b : Answer ι) : Prop where
  valid : X.Valid b
  range : ∀ i ∈ b.tasks, contained T l u i
  safe : ∀ i ∈ b.tasks, ∀ h < g, ∀ p ∈ palette r a h, protects X i (b.addr i) p

def bottom (X : Instance ι) (j : Mark ι) := trial.split (room X j.1) j.2

structure Stack (l u : ℕ) (js : List (Mark ι)) (b : Answer ι) : Prop
    extends Stored T r a g l u b where
  marks : ∀ j ∈ js, j.1 ∈ b.tasks
  kinds : ∀ i ∈ b.tasks, (∃ j ∈ js, j.1 = i ∧ b.addr i = bottom X j) ∨
    ((∀ j ∈ js, ¬ X.Meet i j.1) ∧ ∀ p ∈ palette r a g, protects X i (b.addr i) p)

variable {T r a g} {l t u : ℕ} {i j : ι} {b c : Answer ι} {p : Place}

theorem separate (hi : T.last i < T.first j) : ¬ X.Meet i j := by
  intro h
  rcases le_total (X.start i) (X.start j) with hl|hl
  · exact hi.not_ge ((T.starts i j).mpr ⟨hl,h.2⟩).2
  · exact hi.not_ge (((T.starts j i).mpr ⟨hl,h.1⟩).1.trans (T.length _))

theorem different (hi : contained T l t i) (hj : contained T t u j) : ¬ X.Meet i j :=
  separate (hi.2.trans_le hj.1)

theorem location {j : Mark ι} (h : trial.right p.2 ≤ side X j p.1) :
    protects X j.1 (bottom X j) p := by
  rcases endpoints (C := X.capacity) p with ⟨e,_,h'⟩|⟨e,h',_⟩
  · rw [e] at h
    exact .inl (h'.trans_le h)
  · rw [e,side,ite_eq_left rfl] at h
    unfold room at h
    right
    unfold bottom room
    linarith

variable [DecidableEq ι]

def join (b c : Answer ι) := combine b c.tasks c.addr

theorem join_spec (hb : Stored T r a g l t b) (hc : Stored T r a g t u c)
    (hl : l ≤ t) (ht : t ≤ u) :
    Stored T r a g l u (join b c) ∧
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
    (hb : Stack T r a g l t js b) (hc : Stack T r a g t u ks c)
    (hl : l ≤ t) (ht : t ≤ u) :
    Stack T r a g l u (js++ks) (join b c) ∧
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
    Stack T r a g (T.first j.1) (T.last j.1+1) [j] (item X j) := by
  obtain ⟨_,hs,_,hg,hfit⟩ := h
  have hn := div_nonneg (mul_nonneg trial.pos.le hs.le) (by norm_num : (0:ℚ) ≤ 2)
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
  · intro i hi b hb p hp
    rw [mem_singleton.mp hi]
    apply location (j := j)
    apply (offered_above hp hs (by rw [hg]; exact hb)).trans
    unfold side
    split
    · exact hfit.2
    · exact hfit.1
  · intro i hi
    exact .inl ⟨j,List.mem_cons_self,(mem_singleton.mp hi).symm,rfl⟩

end SAP.Tiny.Layer
