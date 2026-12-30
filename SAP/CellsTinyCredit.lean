/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyEntry

@[expose] public section

/-! Charges of comparison tasks contained in an interval split exactly
at any mark they avoid. Thus higher groups and central tasks retain the
full credit of the stored solutions when one more group is added. -/
namespace SAP.Tiny.Layer
open Cells Finset

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) [Fintype ι]

def credit (w : ι → ℚ) (l u : ℕ) :=
  ∑ i, if contained T l u i then w i else 0

def cash [DecidableEq ι] (X : Instance ι) (s : Finset ι) (i : ι) :=
  if i ∈ s then X.profit i else 0

theorem credit_add (w v : ι → ℚ) (l u : ℕ) :
    credit T (fun i => w i + v i) l u = credit T w l u + credit T v l u := by
  simp [credit,ite_add_ite,←sum_add_distrib]

theorem credit_mul (q : ℚ) (w : ι → ℚ) (l u : ℕ) :
    credit T (fun i => q*w i) l u = q*credit T w l u := by
  simp [credit,mul_sum,mul_ite]

theorem credit_cash [DecidableEq ι] (s : Finset ι) (l u : ℕ) :
    credit T (cash X s) l u = X.value (s.filter (contained T l u)) := by
  rw [credit,Instance.value,sum_filter]
  rw [← sum_filter_of_ne (s := univ) (p := (· ∈ s))
    (f := fun i => if contained T l u i then cash X s i else 0)
    (by intro i _ h; by_contra he; simp [cash,he] at h)]
  rw [show univ.filter (· ∈ s) = s by ext; simp]
  exact sum_congr rfl fun i hi => by simp [cash,hi]

theorem credit_split (w : ι → ℚ) {l u : ℕ} {j : ι} (hj : contained T l u j)
    (hh : ∀ i, w i ≠ 0 → ¬X.Meet i j) :
    credit T w l u = credit T w l (T.first j) + credit T w (T.last j + 1) u := by
  rw [credit,credit,credit,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hn : w i = 0
  · simp [hn]
  have h : T.last i < T.first j ∨ T.last j < T.first i := by
    by_contra! h
    apply hh _ hn
    rcases le_total (T.first i) (T.first j) with he|he
    · have ha := (T.starts i j).mp ⟨he,h.1⟩
      exact ⟨ha.1.trans_lt (X.valid _),ha.2⟩
    · have ha := (T.starts j i).mp ⟨he,h.2⟩
      exact ⟨ha.2,ha.1.trans_lt (X.valid _)⟩
  have hi := T.length i
  have hj' := T.length j
  unfold contained at *
  split_ifs <;> first | omega | simp

variable [DecidableEq ι]

def enumerate (z : ι → Choice) (s : Finset ι) :=
  (T.ids.reverse.filter (fun i => decide (i ∈ s))).map fun i => (i,z i)

omit [Fintype ι] in
theorem listed (z : ι → Choice) (s : Finset ι) (j : Mark ι) :
    j ∈ enumerate T z s ↔ j.1 ∈ s ∧ j.2 = z j.1 := by
  obtain ⟨i,c⟩ := j
  simp [enumerate,T.all,eq_comm]

omit [Fintype ι] in
theorem profit (z : ι → Choice) (s : Finset ι) :
    ((enumerate T z s).map fun j => X.profit j.1).sum = X.value s := by
  have hn := List.nodup_reverse.mpr T.nodup
  have he : (T.ids.reverse.filter (fun i => decide (i ∈ s))).toFinset = s := by
    ext; simp [T.all]
  rw [enumerate,List.map_map]
  have h := List.sum_toFinset X.profit (hn.filter (fun i => decide (i ∈ s)))
  rw [he] at h
  exact h.symm

omit [Fintype ι] in
theorem ordered (z : ι → Choice) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬X.Meet i j) :
    (enumerate T z s).Pairwise (fun i j => T.last i.1 < T.first j.1) := by
  let ys := T.ids.reverse.filter (fun i => decide (i ∈ s))
  have hs : ys.Pairwise (fun i j => T.first i ≤ T.first j) :=
    List.Pairwise.filter _ (by simpa only [List.pairwise_reverse] using T.sorted)
  have hn : ys.Nodup := (List.nodup_reverse.mpr T.nodup).filter _
  rw [enumerate,List.pairwise_map]
  apply (hs.and hn).imp_of_mem
  intro i j hi hj hij
  by_contra! he
  have ha := (T.starts i j).mp ⟨hij.1,he⟩
  exact h _ (of_decide_eq_true (List.mem_filter.mp hi).2) _
    (of_decide_eq_true (List.mem_filter.mp hj).2) hij.2 ⟨ha.1.trans_lt (X.valid _),ha.2⟩

omit [DecidableEq ι] in
theorem prize_credit (r : ℚ) (a : ℕ) (g : ℤ) (l u : ℕ) (H : Table ι)
    (w : ι → ℚ) (clean : ℕ → Prop)
    (hc : ∀ b t, b ≤ t → t ≤ m → clean b → clean t → credit T w b t ≤ X.value (H b t).tasks)
    (hu : u ≤ m) (p : Option (Mark ι)) (js : List (Mark ι))
    (hleft : clean (left T l p)) (hright : clean u)
    (hclean : ∀ j ∈ js, clean (T.first j.1) ∧ clean (T.last j.1 + 1))
    (hs : js.Pairwise (fun i j => T.last i.1 < T.first j.1))
    (hl : left T l p ≤ u) (hf : ∀ j ∈ js, contained T (left T l p) u j.1)
    (hh : ∀ j ∈ js, ∀ i, w i ≠ 0 → ¬X.Meet i j.1) :
    credit T w (left T l p) u + (js.map fun j => X.profit j.1).sum ≤
      (program T r a g l u H).prize p js := by
  induction js generalizing p with
  | nil => rw [List.map_nil,List.sum_nil,add_zero]; exact hc _ _ hl hu hleft hright
  | cons j js ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    have hj := hf j List.mem_cons_self
    obtain ⟨hlc,hrc⟩ := hclean _ List.mem_cons_self
    have h₁ := hc _ _ hj.1 ((T.length j.1).trans (hj.2.le.trans hu)) hleft hlc
    have h₂ := ih (some j) hrc (fun t ht => hclean t (List.mem_cons_of_mem _ ht)) hb hj.2
      (fun t ht => ⟨ha _ ht,(hf _ (List.mem_cons_of_mem _ ht)).2⟩)
      (fun t ht => hh t (List.mem_cons_of_mem _ ht))
    rw [credit_split T w hj (hh _ List.mem_cons_self),List.map_cons,List.sum_cons,Marks.prize]
    change _ ≤ X.value (H (left T l p) (T.first j.1)).tasks + X.profit j.1 + _
    change credit T w (T.last j.1 + 1) u + _ ≤ _ at h₂
    linarith

end SAP.Tiny.Layer
