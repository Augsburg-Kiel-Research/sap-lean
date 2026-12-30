/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerDividers

@[expose] public section

/-! # Partitioning the address strip by the dividers that have both guards -/

namespace SAP.Lower.Gadget
open Finset

variable {n m P : ℕ}

def useful : Job n m P → Bool
  | .g _ | .h _ | .a _ | .reward _ _ | .early _ | .late _ => true
  | _ => false

def label {d : ℕ} (i : Fin d) : ℕ := i.val+1

theorem label_inj {d : ℕ} : Function.Injective (@label d) :=
  fun _ _ h => Fin.ext (Nat.add_right_cancel h)

def wall (n i : ℕ) : ℚ := anchor n+gapWidth n (Icc (i+1) n)
def floorAt (n i : ℕ) : ℚ := wall n i + if i < n then divider n else 0

theorem wall_n (n : ℕ) : wall n n = anchor n := by
  simp [wall,gapWidth]

theorem wall_distance {a b : ℕ} (ha : a < b) (hb : b ≤ n) :
    wall n a = floorAt n b + gapWidth n (Icc (a+1) b) := by
  rcases hb.eq_or_lt with rfl|hb'
  · simp [floorAt,wall_n,show wall b a = anchor b+gapWidth b (Icc (a+1) b) from rfl]
  · unfold floorAt wall
    rw [ite_eq_left hb',split_width (a := a+1) (b := n) (k := b) ha hb']
    ring

structure Positioned (G : Gadget n m P) where
  s : Finset (Job n m P)
  y : Job n m P → ℝ
  upper : Job.upper ∈ s
  lower : Job.lower ∈ s
  frame : Frame G.raw s y .lower .upper

namespace Positioned

variable {G : Gadget n m P} (A : Positioned G)

def fixedBars : Finset (Fin (n-1)) :=
  univ.filter (fun i => Job.bar i ∈ A.s ∧ Job.startGuard i ∈ A.s ∧ Job.endGuard i ∈ A.s)

def cuts : Finset ℕ := insert 0 (A.fixedBars.image label)

def jobs : Finset (Job n m P) := A.s.filter fun j => useful j

theorem fixed_iff (i : Fin (n-1)) : i ∈ A.fixedBars ↔ Fixed A.s i := by
  simp [fixedBars,Fixed]

theorem mem_cuts {a : ℕ} : a ∈ A.cuts ↔ a = 0 ∨ ∃ i, Fixed A.s i ∧ label i = a := by
  simp [cuts,A.fixed_iff]

theorem cut_lt (a : A.cuts) : a.val < n := by
  rcases A.mem_cuts.mp a.property with h|⟨i,_,h⟩
  · rw [h]; exact G.positive
  · unfold label at h; omega

def ends (a : A.cuts) : Finset ℕ := insert n (A.cuts.filter fun b => a.val < b)
def nextCut (a : A.cuts) : ℕ := (A.ends a).min' (insert_nonempty _ _)
def cells (a : A.cuts) : Finset ℕ := Icc (a.val+1) (A.nextCut a)

theorem step (a : A.cuts) : a.val < A.nextCut a ∧ A.nextCut a ≤ n ∧
    (A.nextCut a = n ∨ A.nextCut a ∈ A.cuts) := by
  have hl : A.nextCut a ≤ n := min'_le (A.ends a) n (mem_insert_self _ _)
  have he : A.nextCut a ∈ A.ends a := min'_mem _ _
  rcases mem_insert.mp he with h|h
  · exact ⟨h.symm ▸ A.cut_lt a,hl,Or.inl h⟩
  · exact ⟨(mem_filter.mp h).2,hl,Or.inr (mem_filter.mp h).1⟩

theorem next_le (a : A.cuts) {b : ℕ} (hb : b ∈ A.cuts) (h : a.val < b) : A.nextCut a ≤ b :=
  min'_le (A.ends a) b (mem_insert_of_mem (mem_filter.mpr ⟨hb,h⟩))

theorem cells_nonempty (a : A.cuts) : (A.cells a).Nonempty :=
  ⟨A.nextCut a,mem_Icc.mpr ⟨(A.step a).1,le_rfl⟩⟩

theorem cells_subset (a : A.cuts) : A.cells a ⊆ Icc 1 n := by
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨by omega,hu.trans (A.step a).2.1⟩

theorem cells_disjoint (a b : A.cuts) (h : a ≠ b) : Disjoint (A.cells a) (A.cells b) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hj
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun he => h (Subtype.ext he)) with hl|hl
  · have := A.next_le a b.property hl
    omega
  · have := A.next_le b a.property hl
    omega

theorem cover : univ.biUnion A.cells = Icc 1 n := by
  ext i
  constructor
  · intro h
    obtain ⟨a,_,hi⟩ := mem_biUnion.mp h
    exact A.cells_subset a hi
  · intro hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    let t := A.cuts.filter fun a => a < i
    have ht : t.Nonempty := ⟨0,mem_filter.mpr ⟨A.mem_cuts.mpr (Or.inl rfl),hl⟩⟩
    have hm := mem_filter.mp (max'_mem t ht)
    let a : A.cuts := ⟨t.max' ht, hm.1⟩
    refine mem_biUnion.mpr ⟨a,mem_univ _,mem_Icc.mpr ⟨hm.2,?_⟩⟩
    rcases (A.step a).2.2 with he|he
    · exact hu.trans he.ge
    by_contra! h
    have hh : A.nextCut a ≤ a.val := le_max' t _ (mem_filter.mpr ⟨he,h⟩)
    exact (not_le_of_gt (A.step a).1) hh

theorem meets {j : Job n m P} (hj : j ∈ A.jobs) :
    Together G.raw A.s .lower j ∧ Together G.raw A.s .upper j ∧
    ∀ i, Fixed A.s i → Together G.raw A.s (.bar i) j := by
  obtain ⟨hs,hu⟩ := mem_filter.mp hj
  have hn := G.positive
  have hm := G.four
  have hj' : start j ≤ 3*n+m+1 ∧ 2*n < G.stop j := by
    cases j <;> simp only [useful] at hu <;> first | contradiction | (simp only [start,stop];omega)
  refine ⟨G.together A.lower hs ?_ ?_ ?_,G.together A.upper hs ?_ ?_ ?_,?_⟩
  · rintro rfl; contradiction
  · exact hj'.2
  · simp only [stop]; omega
  · rintro rfl; contradiction
  · simp only [start]; omega
  · simp only [stop]; omega
  intro i hi
  refine G.together hi.1 hs ?_ ?_ ?_
  · rintro rfl; contradiction
  · simp only [start]; omega
  · simp only [stop]; omega

/-- Each selected cell task, reward or selector can be assigned to one
gap. The same assignment works at every slot. -/
theorem region {j : Job n m P} (hj : j ∈ A.jobs) :
    ∃ a : A.cuts, (floorAt n (A.nextCut a) : ℝ) ≤ A.y j ∧
      A.y j+G.height j ≤ wall n a := by
  obtain ⟨hlo,hup,hbar⟩ := A.meets hj
  have h₀ : A.y j+G.height j ≤ wall n 0 := by
    have ht : A.y .upper+(anchor n : ℝ) = capacity n (Icc 1 n) := A.frame.top
    have he : capacity n (Icc 1 n) = wall n 0+anchor n := by
      change 2*anchor n + gapWidth n (Icc 1 n) = anchor n+gapWidth n (Icc 1 n)+anchor n
      ring
    rw [he,Rat.cast_add] at ht
    have hh : A.y j+G.height j ≤ A.y .upper := A.frame.below hup
    linarith
  classical
  let t := A.cuts.filter fun a => A.y j+G.height j ≤ wall n a
  have ht : t.Nonempty := ⟨0,mem_filter.mpr ⟨A.mem_cuts.mpr (Or.inl rfl),h₀⟩⟩
  have hm := mem_filter.mp (max'_mem t ht)
  let a : A.cuts := ⟨t.max' ht,hm.1⟩
  refine ⟨a,?_,hm.2⟩
  by_cases he : A.nextCut a = n
  · rw [he]
    simp only [floorAt,wall_n,lt_self_iff_false,ite_false,add_zero]
    exact A.frame.above hlo
  have hn : A.nextCut a < n := lt_of_le_of_ne (A.step a).2.1 he
  have hb := (A.step a).2.2.resolve_left he
  have hl : ¬A.y j+G.height j ≤ wall n (A.nextCut a) := by
    intro hs
    have hh : A.nextCut a ≤ a.val := le_max' t _ (mem_filter.mpr ⟨hb,hs⟩)
    exact (not_le_of_gt (A.step a).1) hh
  obtain ⟨i,hi,heq⟩ := (A.mem_cuts.mp hb).resolve_left (by have := (A.step a).1;omega)
  have hy : A.y (.bar i) = (wall n (A.nextCut a) : ℝ) := by
    rw [← heq]
    exact G.bar_fixed A.frame A.upper A.lower hi
  have hsep := (hbar i hi).sep A.frame.fit
  rw [hy] at hsep
  rw [floorAt,ite_eq_left hn,Rat.cast_add]
  exact hsep.resolve_right hl

noncomputable def owner (j : Job n m P) : A.cuts :=
  if h : j ∈ A.jobs then Classical.choose (A.region h) else ⟨0,A.mem_cuts.mpr (Or.inl rfl)⟩

noncomputable def localJobs (a : A.cuts) := A.jobs.filter fun j => A.owner j = a

theorem bounds (a : A.cuts) {j : Job n m P} (hj : j ∈ A.localJobs a) :
    (floorAt n (A.nextCut a) : ℝ) ≤ A.y j ∧
      A.y j+G.height j ≤ (floorAt n (A.nextCut a) : ℝ)+gapWidth n (A.cells a) := by
  obtain ⟨hs,he⟩ := mem_filter.mp hj
  have h := Classical.choose_spec (A.region hs)
  unfold owner at he
  rw [dite_eq_left hs] at he
  rw [he,wall_distance (A.step a).1 (A.step a).2.1,Rat.cast_add] at h
  exact h

end Positioned
end SAP.Lower.Gadget
