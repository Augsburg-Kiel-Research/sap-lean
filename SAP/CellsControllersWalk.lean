/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllers

@[expose] public section

/-!
# Continuity across cuts

Inside a controller's lifetime the two incident slots agree exactly.
When all scalar slots are high, a low controller must extend to one
of the two prescribed cuts because its witness cannot lie inside.
-/
namespace SAP.Mixed.Controls
open Cells

variable {ι K : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (C : Controls ι K)
    {s u : State K m} {xs ys : List (Arc K m)} {x y : Arc K m} {d : Bool} {j : K}

theorem left_mem :
    j ∈ (C.left T x).2 d ↔ j ∈ x.2 d ∧ T.first (C.label j) < x.1.val := by
  unfold left
  cases h : x.2 d with
  | none => simp [h]
  | some l =>
    simp only [Option.mem_def,h,Option.filter_some,decide_eq_true_eq]
    split <;> simp_all <;> rintro rfl <;> assumption

theorem right_mem :
    j ∈ (C.right T x).2 d ↔ j ∈ x.2 d ∧ x.1.val < T.last (C.label j) := by
  unfold right
  cases h : x.2 d with
  | none => simp [h]
  | some l =>
    simp only [Option.mem_def,h,Option.filter_some,decide_eq_true_eq]
    split <;> simp_all <;> rintro rfl <;> assumption

variable [DecidableEq ι] [DecidableEq K] [Fintype ι]

theorem walk_cons :
    (C.sweep T).walk s (x::xs) ↔
      C.left T x = s ∧ C.Good T x ∧ (C.sweep T).walk (C.right T x) xs := by
  erw [SlotGraph.walk,mem_edges]
  simp [sweep,and_assoc]

theorem times (hw : (C.sweep T).walk s xs) (hx : x ∈ xs) : s.1.val ≤ x.1.val := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨rfl,_,hh⟩ := (C.walk_cons T).mp hw
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_rfl
    · exact (Nat.le_succ _).trans (ih hh hx)

theorem legal (hw : (C.sweep T).walk s xs) (hx : x ∈ xs) : C.Good T x := by
  induction xs generalizing s with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨_,hg,hh⟩ := (C.walk_cons T).mp hw
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hg
    · exact ih hh hx

def Past (d : Bool) (j : K) (s u : State K m) :=
  j ∈ s.2 d → C.witness j < s.1.val → j ∈ u.2 d
def Future (d : Bool) (j : K) (s u : State K m) :=
  j ∈ s.2 d → s.1.val ≤ C.witness j → j ∈ u.2 d

variable {a : ℕ} {g : ℤ}

theorem propagate (hx : (C.sweep T).walk s xs) (hy : (C.sweep T).walk u ys)
    (ht : xs.map Prod.fst = ys.map Prod.fst)
    (high : ∀ x ∈ xs, High a g (C.scalar x.2))
    (low : ¬ High a g (C.limit j))
    (hp : C.Past d j s u)
    (hf : C.Future d j ((C.sweep T).finish s xs) ((C.sweep T).finish u ys)) :
    C.Future d j s u ∧ ∀ x ∈ xs, ∀ y ∈ ys, x.1 = y.1 → j ∈ x.2 d → j ∈ y.2 d := by
  induction xs generalizing s u ys with
  | nil => cases ys <;> first | contradiction | exact ⟨hf,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl,hg,hw⟩ := (C.walk_cons T).mp hx
      obtain ⟨rfl,_,hw'⟩ := (C.walk_cons T).mp hy
      obtain ⟨hxy,hte⟩ := List.cons.inj ht
      have ne (hm : j ∈ x.2 d) : C.witness j ≠ x.1.val := by
        intro he
        apply low
        rw [(hg d j hm).2.2.1 he]
        exact high x List.mem_cons_self
      have past (hm : j ∈ x.2 d) (he : C.witness j < x.1.val) : j ∈ y.2 d :=
        ((C.left_mem T).mp (hp ((C.left_mem T).mpr
          ⟨hm,((hg d j hm).2.1.1.trans_lt he)⟩) he)).1
      have hn : C.Past d j (C.right T x) (C.right T y) := by
        intro hj hh
        obtain ⟨hm,hb⟩ := (C.right_mem T).mp hj
        have h₁ := lt_of_le_of_ne (Nat.lt_succ_iff.mp
          (show C.witness j < x.1.val+1 from hh)) (ne hm)
        exact (C.right_mem T).mpr ⟨past hm h₁,by rwa [← hxy]⟩
      obtain ⟨hu,hh⟩ := ih hw hw' hte (fun _ h => high _ (List.mem_cons_of_mem _ h)) hn hf
      have future (hm : j ∈ x.2 d) (he : x.1.val < C.witness j) : j ∈ y.2 d :=
        ((C.right_mem T).mp (hu ((C.right_mem T).mpr
          ⟨hm,he.trans_le (hg d j hm).2.1.2⟩) he)).1
      constructor
      · intro hj hh
        obtain ⟨hm,hb⟩ := (C.left_mem T).mp hj
        have h₁ := lt_of_le_of_ne (show x.1.val ≤ C.witness j from hh) (ne hm).symm
        exact (C.left_mem T).mpr ⟨future hm h₁,by rwa [← hxy]⟩
      · intro z hz w hw'' he hm
        rcases List.mem_cons.mp hz with rfl|hz <;> rcases List.mem_cons.mp hw'' with rfl|hw''
        · exact (lt_or_gt_of_ne (ne hm)).elim (past hm) (future hm)
        · have hb : y.1.val + 1 ≤ w.1.val := C.times T hw' hw''
          omega
        · have hb : x.1.val + 1 ≤ z.1.val := C.times T hw hz
          omega
        · exact hh _ hz _ hw'' he hm

end SAP.Mixed.Controls
