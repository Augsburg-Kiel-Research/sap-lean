/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyPositive

@[expose] public section

/-! Full-height tasks are a final longest-path problem with gap values
supplied by the table of strictly positive marks. -/
namespace SAP.Tiny.Layer
open Cells Finset

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (H : Table ι)

def zero : Marks T (Mark ι) 0 where
  marks := T.ids.product (List.finRange (2*trial.n+1))
  all _ := List.mem_product.mpr ⟨T.all _,List.mem_finRange _⟩
  usable j := decide (room X j.1 = 0)
  label := Prod.fst
  openAt _ _ := false
  permit _ := false
  gain j := X.profit j.1
  gap p q := X.value (H (left T 0 p) (right T m q)).tasks

theorem as_prize (r : ℚ) (a : ℕ) (g : ℤ) (p : Option (Mark ι)) (js : List (Mark ι)) :
    (zero T H).prize p js = (program T r a g 0 m H).prize p js := by
  induction js generalizing p with
  | nil => rfl
  | cons j js ih =>
    rw [Marks.prize,Marks.prize,ih]
    rfl

theorem cleared {r : ℚ} {a : ℕ} {g : ℤ} {l u : ℕ} {b : Answer ι}
    (h : Stored T r a g l u b) : Stored T 0 0 0 l u b := by
  refine ⟨h.valid,h.range,?_⟩
  intro i hi z hz p hp
  have hp' := (member.mp hp).2
  unfold Grid.right at hp'
  linarith [left_nonneg p.2,trial.width_pos p.2.1]

theorem zero_item (j : Mark ι) (h : room X j.1 = 0) :
    Stored T 0 0 0 (T.first j.1) (T.last j.1+1) (item X j) := by
  have hb : bottom X j = 0 := by simp [bottom,h,Grid.split]
  have hv : X.Valid (item X j) := by
    constructor
    · simp [item,hb]
    · have he := sub_eq_zero.mp h
      simp [item,hb,he]
    · simp [item]
  refine ⟨hv,?_,?_⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨le_rfl,Nat.lt_succ_self _⟩
  · intro i hi z hz p hp
    have hp' := (member.mp hp).2
    unfold Grid.right at hp'
    linarith [left_nonneg p.2,trial.width_pos p.2.1]

variable [DecidableEq ι]

theorem zero_weave {r : ℚ} {a : ℕ} {g : ℤ}
    (hh : Sound T r a g H)
    (p : Option (Mark ι)) (js : List (Mark ι)) (hp : left T 0 p ≤ m)
    (ho : (zero T H).ordered js)
    (hfirst : ∀ j ∈ js, left T 0 p ≤ T.first j.1) :
    Stored T 0 0 0 (left T 0 p) m (weave T 0 m H p js) ∧
      X.value (weave T 0 m H p js).tasks = (zero T H).prize p js := by
  induction js generalizing p with
  | nil => exact ⟨cleared T (hh _ _ hp le_rfl),rfl⟩
  | cons j js ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho.2
    have hj : room X j.1 = 0 := of_decide_eq_true (ho.1 _ List.mem_cons_self)
    have h₁ := hfirst _ List.mem_cons_self
    have h₂ : T.first j.1 ≤ T.last j.1+1 := (T.length _).trans (Nat.le_succ _)
    have h₃ : T.last j.1+1 ≤ m := T.ends _
    obtain ⟨hs,hv⟩ := ih (some j) h₃
      ⟨fun _ h => ho.1 _ (List.mem_cons_of_mem _ h),hb⟩ ha
    obtain ⟨hs',hv',_⟩ := join_spec (zero_item T j hj) hs h₂ h₃
    obtain ⟨hs'',hv'',_⟩ := join_spec (cleared T (hh _ _ h₁ (h₂.trans h₃))) hs' h₁ (h₂.trans h₃)
    refine ⟨hs'',?_⟩
    rw [weave,hv'',hv',hv,Marks.prize]
    have hi : X.value (item X j).tasks = X.profit j.1 := by simp [item,Instance.value]
    rw [hi,← add_assoc]
    rfl

def finalMarks :=
  Marks.selected ((zero T H).network.best T.ids.reverse none)

def finish := weave T 0 m H none (finalMarks T H)

theorem final_spec {r : ℚ} {a : ℕ} {g : ℤ} (hh : Sound T r a g H) :
    X.Valid (finish T H) ∧
      ∀ js, (zero T H).ordered js → (zero T H).prize none js ≤ X.value (finish T H).tasks := by
  let Z := zero T H
  let N := Z.network
  have hr := N.best_route T.ids.reverse none
  have ho : Z.ordered (finalMarks T H) := Z.ordered_of_route hr
  obtain ⟨hv,hv'⟩ := zero_weave T H hh none _ (Nat.zero_le _) ho (fun _ _ => Nat.zero_le _)
  refine ⟨hv.valid,?_⟩
  intro js hs
  have hsort : T.ids.reverse.Pairwise (fun i j => T.first i ≤ T.first j) := by
    simpa only [List.pairwise_reverse] using T.sorted
  obtain ⟨es,hroute,he,_⟩ := Z.announce T.ids.reverse hsort none js hs
    (fun j _ => ⟨T.all _ |> List.mem_reverse.mpr,by simp⟩)
  obtain ⟨p,_,_,hp⟩ := N.path T hroute [] rfl (List.nodup_reverse.mpr T.nodup)
  have hc := (N.graph T).charge_nonneg p T.ids.reverse
  rw [finish,hv',← he,finalMarks,← Z.rewards hr,← Z.rewards hroute]
  exact add_le_add_right ((le_add_of_nonneg_left hc).trans hp.le) _

end SAP.Tiny.Layer
