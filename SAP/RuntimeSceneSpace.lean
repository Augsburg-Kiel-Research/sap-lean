/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneStored

@[expose] public section

/-! # A polynomial guard for complete dissection tables, including binary rational credits -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


def SumSize (c d : ℕ) := ∀ xs : List ℚ, bits xs.sum ≤ c * (bits xs+1)^d

theorem sumSize : ∃ c d : ℕ, SumSize c d :=
  ((Runs.input (id : List ℚ → List ℚ)).sum).size.exists_le

namespace Source
variable (D : Source)

def paySpace (k c d : ℕ) :=
  c * (k*D.ids.length * (2*bits (D.ids.map D.X.profit)+1) + 1)^d

def rowSpace (m b n c d : ℕ) :=
  (2*b+1) + (2*1+1) + (2*(m * (2*((n+1)*b)+1))+1) +
    (2*(D.ids.length * (2*(3+b)+1))+1) + D.paySpace ((n+1)*m) c d

def tableSpace (m b n c d : ℕ) :=
  b*2 * (2*D.rowSpace m b n c d + 1)

variable {D} {k m b n c d : ℕ} {v : ℚ} {rs : List (Scene.Record D.Label)}

theorem Paid.bits_le (h : D.Paid k v) (hs : SumSize c d) :
    bits v ≤ D.paySpace k c d := by
  obtain ⟨l,hl,rfl⟩ := h
  apply (hs _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  exact bits_map hl fun i _ => bits_mem (List.mem_map_of_mem (D.all i))

theorem Stored.bits_le (h : D.Stored m b k rs) (hn : k ≤ n) (hs : SumSize c d) :
    bits (rs.map (D.saved m)) ≤ D.tableSpace m b n c d := by
  apply bits_map h.1
  intro t ht
  obtain ⟨hv,hr,hu⟩ := h.2 _ ht
  have hh : bits (List.ofFn (fun j : Fin m => D.view (t.saved.frame j.val))) ≤
      m * (2*((n+1)*b)+1) := by
    apply bits_list (by simp)
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact (hu.trace _ j.isLt).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hn))
  have ha := D.answer_bits _ b hu.output
  have hc := (hu.paid.mono (Nat.mul_le_mul (Nat.succ_le_succ hn)
    ((Nat.sub_le _ _).trans hv))).bits_le hs
  change bits t.saved.credit ≤ D.paySpace ((n+1)*m) c d at hc
  have hf : bits t.flag = 1 := by cases t.flag <;> rfl
  simp only [saved,parcel,bits_pair,rowSpace]
  omega

end Source

variable {b n : Ω → ℕ}

theorem HasInput.paySpace (h : HasInput e D) (hn : Runs e n) (c d : ℕ) :
    Runs e (fun x => (D x).paySpace (n x) c d) := by
  have ht := Scan.map h.ids (fun x => (D x).X.profit) HasJobs.item.profit
  have hu := ((Runs.const 2).times ht.length).plus (.const 1)
  have hv := ((hn.times h.num).times hu).plus (.const 1)
  exact (Runs.const c).times (hv.powN d)

theorem HasInput.tableSpace (h : HasInput e D) (hm : Runs e m) (hb : Runs e b)
    (hn : Runs e n) (c d : ℕ) :
    Runs e (fun x => (D x).tableSpace (m x) (b x) (n x) c d) := by
  have hs := hn.plus (.const 1)
  have hh := h.paySpace (hs.times hm) c d
  have twice {f : Ω → ℕ} (hf : Runs e f) : Runs e (fun x => 2 * f x + 1) :=
    ((Runs.const 2).times hf).plus (.const 1)
  have ht := twice (hm.times (twice (hs.times hb)))
  have ha := twice (h.num.times (twice ((Runs.const 3).plus hb)))
  have hu := ((((twice hb).plus (.const (2*1+1))).plus ht).plus ha).plus hh
  exact (hb.times (.const 2)).times (twice hu)

end SAP.Runtime
