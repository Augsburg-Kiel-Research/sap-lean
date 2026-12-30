/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyCredit

@[expose] public section

/-! The comparison at a cut counts positive marks and tiny tasks of
the remaining levels. A boundary is clean when it cuts no tall task. -/
namespace SAP.Tiny.Layer
open Cells Finset
open Quantitative.Cutoff (e η n σ)

variable {ι : Type} (P : Classes ι) {m : ℕ} (T : Schedule P.X m)
    (a : ℕ) (g : ℤ) (w : ι → ℚ)

def clean (t : ℕ) := ∀ j ∈ P.H, T.last j < t ∨ t ≤ T.first j

def current := P.H.filter fun j => 0 < P.residual j ∧ mark P a j = g

def marksFrom := P.H.filter fun j => 0 < P.residual j ∧ g ≤ mark P a j

def extrasFrom := (kept P a).filter fun i => g ≤ group a (level (P.room i))

def factor : ℚ := (1-11*η)*mass

variable [DecidableEq ι]

def target (i : ι) := w i + cash P.X (marksFrom P a g) i + factor*cash P.X (extrasFrom P a g) i

variable [Fintype ι]

def covers (H : Table ι) :=
  ∀ l u, l ≤ u → u ≤ m → clean P T l → clean P T u →
    credit T (target P a g w) l u ≤ P.X.value (H l u).tasks

omit [Fintype ι] in
theorem target_step : target P a g w = fun i =>
    target P a (g+1) w i + cash P.X (current P a g) i + factor * cash P.X (tasks P a g) i := by
  ext i
  have split (t : Finset ι) (h : ι → ℤ) :
      cash P.X (t.filter (fun j => g ≤ h j)) i =
        cash P.X (t.filter (fun j => g+1 ≤ h j)) i + cash P.X (t.filter (fun j => h j = g)) i := by
    simp only [cash,mem_filter]
    by_cases hmem : i ∈ t
    · simp only [hmem,true_and]
      split_ifs <;> first | omega | simp
    · simp [hmem]
  have hm := split (P.H.filter fun j => 0 < P.residual j) (mark P a)
  simp only [filter_filter] at hm
  have ht := split (kept P a) (fun j => group a (level (P.room j)))
  simp only [target,marksFrom,current,extrasFrom,tasks,hm,ht]
  ring

theorem credit_step (l u : ℕ) :
    credit T (target P a g w) l u =
      credit T (target P a (g+1) w) l u +
      P.X.value ((current P a g).filter (contained T l u)) +
      factor * P.X.value ((tasks P a g).filter (contained T l u)) := by
  rw [target_step P a g w,credit_add,credit_add,credit_mul,credit_cash,credit_cash]

variable {P T a g w} {y : ι → ℝ} {i j : ι} {l u : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem disjoint_time (T : Schedule P.X m) (h : ¬P.X.Meet i j) :
    T.last i < T.first j ∨ T.last j < T.first i := by
  by_contra! h'
  apply h
  rcases le_total (T.first i) (T.first j) with he|he
  · have ha := (T.starts i j).mp ⟨he,h'.1⟩
    exact ⟨ha.1.trans_lt (P.X.valid _),ha.2⟩
  · have ha := (T.starts j i).mp ⟨he,h'.2⟩
    exact ⟨ha.2,ha.1.trans_lt (P.X.valid _)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem boundary (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (T : Schedule P.X m) (hj : j ∈ P.H) :
    clean P T (T.first j) ∧ clean P T (T.last j + 1) := by
  have hs (i : ι) (hi : i ∈ P.H) : i = j ∨ T.last i < T.first j ∨ T.last j < T.first i :=
    or_iff_not_imp_left.mpr fun ne => disjoint_time T (Classes.tall_separated hy hr hi hj ne)
  have ht := T.length j
  constructor <;> intro i hi <;> rcases hs i hi with rfl|h|h <;> omega

omit [Fintype ι] [DecidableEq ι] in
theorem within_cut (hl : clean P T l) (hu : clean P T u) (hi : contained T l u i)
    (hj : j ∈ P.H) (hm : P.X.Meet i j) : contained T l u j := by
  exact ⟨(hl j hj).resolve_left (fun h => separate (h.trans_le hi.1) (P.X.meet_symm hm)),
    (hu j hj).resolve_right (fun h => separate (hi.2.trans_le h) hm)⟩

omit [Fintype ι] in
theorem avoids (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hj : j ∈ current P a g) (i : ι) (hi : target P a (g+1) w i ≠ 0) : ¬P.X.Meet i j := by
  obtain ⟨ht,_,he⟩ := mem_filter.mp hj
  intro hm
  have hw' : w i = 0 := by_contra fun hn => hw _ hn _ ht hm
  have hm' : i ∉ marksFrom P a (g+1) := by
    intro h
    obtain ⟨hi',_,hg⟩ := mem_filter.mp h
    exact Classes.tall_separated hy hr hi' ht (by rintro rfl; omega) hm
  have ht' : i ∉ extrasFrom P a (g+1) := by
    intro h
    obtain ⟨hk,hg⟩ := mem_filter.mp h
    have hu := (active (a := a) (g := group a (level (P.room i))) hy
      (hi := mem_filter.mpr ⟨hk,rfl⟩)).2 j (mem_filter.mpr ⟨ht,hm⟩)
    omega
  exact hi (by simp [target,cash,hw',hm',ht'])

end SAP.Tiny.Layer
