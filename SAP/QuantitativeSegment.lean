/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlotBand

@[expose] public section

/-!
# Segments of a layered path

A pair of optional boundary edges specifies an open segment of the
path. A chain fills exactly the intervening slots. Deleting a marked
edge splits the segment into two chains with a common boundary edge.
-/
namespace SAP.Quantitative.Path
open Finset Cells
variable {ι E σ : Type} {X : Instance ι} {m : ℕ}

structure Layers [Fintype ι] (T : Schedule X m) (E σ : Type) where
  edges : List E
  all : ∀ e, e ∈ edges
  time : E → Fin m
  src : E → σ
  dst : E → σ
  tag : E → ℤ
  gain : E → ℚ
  permit : ι → Bool
  reward : ∀ e, 0 ≤ gain e ∧ gain e ≤ X.value univ

namespace Layers
variable [Fintype ι] {T : Schedule X m} (D : Layers T E σ)

def start (a : Option E) := a.elim 0 (fun e => (D.time e).val + 1)
def stop (b : Option E) := b.elim m (fun e => (D.time e).val)

def Adj (a b : Option E) := D.start a = D.stop b ∧
  ∀ e ∈ a, ∀ f ∈ b, D.dst e = D.src f

instance [DecidableEq σ] (a b : Option E) : Decidable (D.Adj a b) := by
  unfold Adj; infer_instance

def Chain : Option E → Option E → List E → Prop
  | a,b,[] => D.Adj a b
  | a,b,e::es => D.Adj a (some e) ∧ Chain (some e) b es

def Inside (a b : Option E) (i : ι) :=
  D.start a ≤ T.first i ∧ T.last i < D.stop b

instance (a b : Option E) (i : ι) : Decidable (D.Inside a b i) := by
  unfold Inside; infer_instance

def Hits (i : ι) (e : E) := Sweep.Here T i (D.time e).val
instance (i : ι) (e : E) : Decidable (D.Hits i e) := by unfold Hits; infer_instance

def weight (es : List E) := (es.map D.gain).sum

variable {D} {a b : Option E} {xs ys : List E} {e : E} {i : ι}

theorem Chain.length (h : D.Chain a b xs) : D.start a + xs.length = D.stop b := by
  induction xs generalizing a with
  | nil => exact h.1
  | cons e es ih =>
    obtain ⟨hl,hr⟩ := h
    have hu := ih hr
    change (D.time e).val + 1 + es.length = _ at hu
    have he : D.start a = (D.time e).val := hl.1
    rw [List.length_cons]; omega

theorem Chain.range (h : D.Chain a b xs) (he : e ∈ xs) :
    D.start a ≤ (D.time e).val ∧ (D.time e).val < D.stop b := by
  induction xs generalizing a with
  | nil => contradiction
  | cons f es ih =>
    obtain ⟨hl,hr⟩ := h
    have eq : D.start a = (D.time f).val := hl.1
    rcases List.mem_cons.mp he with rfl | he
    · have hp := hr.length
      change (D.time e).val+1 + es.length = _ at hp
      omega
    · obtain ⟨hu,hv⟩ := ih hr he
      change (D.time f).val+1 ≤ _ at hu
      exact ⟨by omega,hv⟩

theorem Chain.filled (h : D.Chain a b xs) {t : ℕ} (hl : D.start a ≤ t) (hu : t < D.stop b) :
    ∃ e ∈ xs, (D.time e).val = t := by
  induction xs generalizing a with
  | nil => exact False.elim (hu.not_ge (h.1.symm.trans_le hl))
  | cons e es ih =>
    obtain ⟨h₁,h₂⟩ := h
    have eq : D.start a = (D.time e).val := h₁.1
    by_cases he : (D.time e).val = t
    · exact ⟨e,List.mem_cons_self,he⟩
    obtain ⟨f,hf,ht⟩ := ih h₂ (by change (D.time e).val + 1 ≤ t; omega)
    exact ⟨f,List.mem_cons_of_mem _ hf,ht⟩

theorem Chain.ordered (h : D.Chain a b xs) :
    xs.Pairwise (fun e f => (D.time e).val < (D.time f).val) := by
  induction xs generalizing a with
  | nil => simp
  | cons e es ih =>
    exact List.pairwise_cons.mpr ⟨fun _ hf => (h.2.range hf).1,ih h.2⟩

theorem Chain.append (hl : D.Chain a (some e) xs) (hr : D.Chain (some e) b ys) :
    D.Chain a b (xs ++ e::ys) := by
  induction xs generalizing a with
  | nil => exact ⟨hl,hr⟩
  | cons f xs ih => exact ⟨hl.1,ih hl.2⟩

theorem Chain.parts (h : D.Chain a b (xs ++ e::ys)) :
    D.Chain a (some e) xs ∧ D.Chain (some e) b ys := by
  induction xs generalizing a with
  | nil => exact h
  | cons f xs ih =>
    obtain ⟨hl,hr⟩ := ih h.2
    exact ⟨⟨h.1,hl⟩,hr⟩

theorem Chain.bounded (h : D.Chain a b xs) :
    0 ≤ D.weight xs ∧ D.weight xs ≤ m * X.value univ := by
  have he : D.stop b ≤ m := by
    cases b with
    | none => exact le_rfl
    | some e => exact (D.time e).isLt.le
  have hh : xs.length ≤ m := by have := h.length; omega
  have hw (l : List E) : 0 ≤ D.weight l ∧ D.weight l ≤ l.length * X.value univ := by
    induction l with
    | nil => simp [weight]
    | cons e l ih =>
      rw [show D.weight (e::l) = D.gain e + D.weight l from rfl,
        List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (X.value univ)]
      exact ⟨add_nonneg (D.reward e).1 ih.1,add_le_add (D.reward e).2 ih.2⟩
  exact ⟨(hw xs).1,(hw xs).2.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (X.value_nonneg _))⟩

theorem Inside.separate (hl : D.Inside a (some e) i) {j : ι} (hr : D.Inside (some e) b j) :
    i ≠ j ∧ ¬ X.Meet i j := by
  have hh : T.last i < T.first j := (show T.last i < (D.time e).val from hl.2).trans_le
    ((Nat.le_succ _).trans hr.1)
  exact ⟨fun eq => hh.not_ge (eq.symm ▸ T.length j),
    fun hm => hh.not_ge ((Path.Board.meet_iff T i j).mpr hm).2⟩

end Layers
end SAP.Quantitative.Path
