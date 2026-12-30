/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMarkSolve
public import SAP.CellsBundlesMarks

@[expose] public section

/-! Each additional expiration coordinate takes one of m+1 unary values. -/
namespace SAP.Runtime
open Cells


open Bundles

def expiryCode (m k : ℕ) : Expiry m k ↪ List ℕ where
  toFun x := List.ofFn (fun c => (x c).val)
  inj' := by
    intro x y he
    funext c
    exact Fin.ext (congrFun (List.ofFn_injective he) c)

theorem expiry_cons {m k : ℕ} (f : Expiry m k) (t : Fin (m+1)) :
    expiryCode m (k+1) (Fin.cons t f) = t.val :: expiryCode m k f := by
  simp [expiryCode,List.ofFn_succ]

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {m k : Ω → ℕ}
    {v : ∀ x, Expiry (m x) (k x)}

abbrev HasExpiry (e : Ω → R) {m k : Ω → ℕ} (v : ∀ x, Expiry (m x) (k x)) :=
  Runs e (fun x => expiryCode (m x) (k x) (v x))

theorem HasExpiry.apply (h : HasExpiry e v) {c : ∀ x, Fin (k x)}
    (hc : Runs e (fun x => (c x).val)) : Runs e (fun x => (v x (c x)).val) :=
  HasColumns.apply (f := fun x j => (v x j).val) h (i := c) hc

theorem Runs.expirations (h : Runs e m) (K : ℕ) :
    Scan e (fun x => clocks (m x) K) (fun x => expiryCode (m x) K) := by
  induction K with
  | zero => exact (Runs.const [[]]).congr fun _ => by simp [clocks,expiryCode]
  | succ k ih =>
    let r := read (fun x => clocks (m x) k) e (fun x => expiryCode (m x) k)
    let s := read (fun u : Cursor (fun x => clocks (m x) k) => List.finRange (m u.w+1)) r
      (fun _ i => i.val)
    have old : Runs s (fun u => expiryCode (m u.w.w) k u.w.item) := (Runs.input s).fst.snd
    have cur : Runs s (fun u => u.item.val) := (Runs.input s).snd
    simp only [clocks]
    apply Scan.bind ih
    apply Scan.mapTo ((h.plus (.const 1)).capture.finRange)
    exact (cur.cons old).congr fun _ => (expiry_cons _ _).symm

theorem Runs.clocksAt (h : Runs e m) (K : ℕ) (hk : ∀ x, k x = K) :
    Scan e (fun x => clocks (m x) (k x)) (fun x => expiryCode (m x) (k x)) :=
  (h.expirations K).congr fun x => by dsimp only; rw [hk]

end SAP.Runtime
