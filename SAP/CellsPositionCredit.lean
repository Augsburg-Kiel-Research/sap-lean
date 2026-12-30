/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionEntry

@[expose] public section

/-! The gap credit for higher layers is independent of the assignment
of bundles and tiny tasks in the current group. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny.Layer (Table room contained credit credit_split credit_add credit_mul credit_cash cash clean)
open Tiny (group)
open Quantitative.Cutoff (e η n)
section

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) [Fintype ι]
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

end

variable {ι : Type} (P : Classes ι) (V : Finset ι) {m : ℕ} (T : Schedule P.X m)
    (a : ℕ) (g : ℤ) (w : ι → ℚ)

def current := P.H.filter fun j => 0 < P.residual j ∧ mark P a j = g

def marksFrom := P.H.filter fun j => 0 < P.residual j ∧ g ≤ mark P a j

def extrasFrom := (kept P V a).filter fun i => g ≤ group a (bucket (P.room i))

def factor : ℚ := (1-11*η)*mass

variable [DecidableEq ι]

def target (i : ι) := w i + cash P.X (marksFrom P a g) i + factor*cash P.X (extrasFrom P V a g) i

variable [Fintype ι]

def covers (H : Table ι) :=
  ∀ l u, l ≤ u → u ≤ m → clean P T l → clean P T u →
    credit T (target P V a g w) l u ≤ P.X.value (H l u).tasks

omit [Fintype ι] in
theorem target_step : target P V a g w = fun i =>
    target P V a (g+1) w i + cash P.X (current P a g) i + factor * cash P.X (tasks P V a g) i := by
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
  have ht := split (kept P V a) (fun j => group a (bucket (P.room j)))
  simp only [target,marksFrom,current,extrasFrom,tasks,hm,ht]
  ring

theorem credit_step (l u : ℕ) :
    credit T (target P V a g w) l u =
      credit T (target P V a (g+1) w) l u +
      P.X.value ((current P a g).filter (contained T l u)) +
      factor * P.X.value ((tasks P V a g).filter (contained T l u)) := by
  rw [target_step P V a g w,credit_add,credit_add,credit_mul,credit_cash,credit_cash]

variable {P V T a g w} {y : ι → ℝ} {i j : ι} {l u : ℕ}

omit [Fintype ι] in
theorem avoids (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hs : V ⊆ P.near) (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hj : j ∈ current P a g) (i : ι) (hi : target P V a (g+1) w i ≠ 0) : ¬P.X.Meet i j := by
  obtain ⟨ht,_,he⟩ := mem_filter.mp hj
  intro hm
  have hw' : w i = 0 := by_contra fun hn => hw _ hn _ ht hm
  have hm' : i ∉ marksFrom P a (g+1) := by
    intro h
    obtain ⟨hi',_,hg⟩ := mem_filter.mp h
    exact Classes.tall_separated hy hr hi' ht (by rintro rfl; omega) hm
  have ht' : i ∉ extrasFrom P V a (g+1) := by
    intro h
    obtain ⟨hk,hg⟩ := mem_filter.mp h
    have hu := (active (a := a) (g := group a (bucket (P.room i))) hy hs
      (hi := mem_filter.mpr ⟨hk,rfl⟩)).2 j (mem_filter.mpr ⟨ht,hm⟩)
    omega
  exact hi (by simp [target,cash,hw',hm',ht'])

end SAP.Position.Layer
