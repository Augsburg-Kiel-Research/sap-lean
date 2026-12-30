/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceEntry

@[expose] public section

namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Position.Layer (Mark left right enumerate listed profit)
open Tiny.Layer (Table room contained credit credit_split credit_add credit_mul credit_cash cash clean)

open Cutoff (e η n)

def factor := (1-11*η)*Tiny.mass
theorem factor_le : factor ≤ 1 := by norm_num [factor,Tiny.mass,e,n,η]
theorem factor_ge : 1-8*e ≤ factor := by norm_num [factor,Tiny.mass,e,n,η]

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem prize_credit (r z : ℚ) (t : ℕ) (l u : ℕ) (H : Table ι)
    (w : ι → ℚ) (clean : ℕ → Prop)
    (hc : ∀ b t, b ≤ t → t ≤ m → clean b → clean t → credit T w b t ≤ X.value (H b t).tasks)
    (hu : u ≤ m) (p : Option (Mark ι)) (js : List (Mark ι))
    (hleft : clean (left T l p)) (hright : clean u)
    (hclean : ∀ j ∈ js, clean (T.first j.1) ∧ clean (T.last j.1 + 1))
    (hs : js.Pairwise (fun i j => T.last i.1 < T.first j.1))
    (hl : left T l p ≤ u) (hf : ∀ j ∈ js, contained T (left T l p) u j.1)
    (hh : ∀ j ∈ js, ∀ i, w i ≠ 0 → ¬X.Meet i j.1) :
    credit T w (left T l p) u + (js.map fun j => X.profit j.1).sum ≤
      (program T r z t l u H).prize p js := by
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

structure Invoice (ι : Type) where
  tall : Finset ι
  small : Finset ι
  mark : ι → ℤ
  body : ι → ℤ
  w : ι → ℚ

namespace Invoice
variable (I : Invoice ι) (k : ℤ) (ks : List ℤ)
def current := I.tall.filter fun i => I.mark i = k
def tasks := I.small.filter fun i => I.body i = k
def fromTall := I.tall.filter fun i => I.mark i ∈ ks
def fromSmall := I.small.filter fun i => I.body i ∈ ks
def target (X : Instance ι) (i : ι) :=
  I.w i + cash X (I.fromTall ks) i + factor * cash X (I.fromSmall ks) i

omit [Fintype ι] in
theorem split (X : Instance ι) (hk : k ∉ ks) :
    I.target (k::ks) X = fun i => I.target ks X i + cash X (I.current k) i +
      factor * cash X (I.tasks k) i := by
  funext i
  have e (U : Finset ι) (q : ι → ℤ) :
      cash X (U.filter fun j => q j ∈ k::ks) i =
        cash X (U.filter fun j => q j ∈ ks) i + cash X (U.filter fun j => q j = k) i := by
    by_cases h : q i = k
    · simp [cash,h,hk]
    · simp [cash,h]
  unfold target fromTall fromSmall current tasks
  rw [e,e]
  ring

theorem step (hk : k ∉ ks) (l u : ℕ) :
    credit T (I.target (k::ks) X) l u =
      credit T (I.target ks X) l u + X.value ((I.current k).filter (contained T l u)) +
      factor * X.value ((I.tasks k).filter (contained T l u)) := by
  rw [I.split k ks X hk,credit_add,credit_add,credit_mul,credit_cash,credit_cash]

def Covers (C : ℕ → Prop) (H : Table ι) :=
  ∀ l u, l ≤ u → u ≤ m → C l → C u → credit T (I.target ks X) l u ≤ X.value (H l u).tasks

end Invoice
end SAP.Quantitative.Price.Layer
