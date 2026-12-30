/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeRecord
public import SAP.RuntimeAdvance

@[expose] public section

/-! # Expiring and inserting records on the actual clock vectors -/
namespace SAP.Runtime
open Cells


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R}
    {n d k t : Ω → ℕ} {s : Ω → RecordState} {q : Ω → Counter}
    {f : ∀ x, Fin (k x) → RecordState}

theorem HasTree.addTokens (h : HasTree e q) (ht : Runs e t) (hd : Runs e d)
    (power : Runs e (fun x => 2^(d x) : Ω → ℕ)) (hn : Runs e n) :
    HasTree e (fun x => Counter.addTokens (d x) (t x) (q x) (n x)) := by
  let a := fun x => Counter.addTokens (d x) (t x) (q x)
  let state := fun x i => (a x i).encode
  have b := (HasTree.size h |>.bound.add hn.bound)
  have size := (((Turing.MultiTapeTM.PolyBounded.const 2).mul b).add (.const 1)).mul
    (.const (2*1+1))
  refine hn.iter state h ?_ size ?_
  · have old : HasTree (iterInput e n state) (fun u => a u.w u.i) := Runs.prev
    exact old.insert ht.outer hd.outer power.outer
  · intro x i hi
    apply (bits_bools _).trans
    apply Nat.mul_le_mul_right
    rw [Counter.length_encode,Counter.addTokens_size]
    omega

theorem HasClock.expire (h : HasClock e s) (ht : Runs e t) (hd : Runs e d)
    (power : Runs e (fun x => 2^(d x) : Ω → ℕ)) :
    HasClock e (fun x => (s x).expire (d x) (t x)) :=
  (h.tree.trim ht hd power).pair h.stop

theorem HasClock.accept (h : HasClock e s) (ht : Runs e t) (hd : Runs e d)
    (power : Runs e (fun x => 2^(d x) : Ω → ℕ)) (hn : Runs e n) :
    HasClock e (fun x => (s x).accept (d x) (t x) (n x)) := by
  have succ := ht.plus (.const 1)
  have mx := ((h.stop.leN succ).branch succ h.stop).congr
    (f' := fun x => max (s x).stop (t x+1)) (fun _ => (max_def _ _).symm)
  exact (h.tree.addTokens ht hd power hn).pair mx

theorem HasClocks.advance (h : HasClocks e f) (hk : Runs e k) (hd : Runs e d)
    (power : Runs e (fun x => 2^(d x) : Ω → ℕ))
    {a : ∀ x, Trace.Arrival (Fin (k x))}
    (start : Runs e (fun x => (a x).start)) (last : Runs e (fun x => (a x).last))
    (cell : Runs e (fun x => (a x).cell.val)) (copies : Runs e (fun x => (a x).copies)) :
    HasClocks e (fun x => Trace.advance (d x) (f x) (a x)) := by
  let c := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hf : HasClocks c (fun u => f u.w) := h.capture
  have hi : Runs c (fun u => u.item.val) := Runs.item _ _ _
  have s := hf.apply (i := fun u => u.item) hi
  have expired := s.expire start.capture hd.capture power.capture
  have accepted := expired.accept last.capture hd.capture power.capture copies.capture
  have eq : Runs c (fun u => decide (u.item = (a u.w).cell)) :=
    (hi.equal cell.capture).congr fun _ => by simp [Fin.ext_iff]
  apply hk.columns
  apply (eq.branch accepted expired).congr
  intro u
  simp only [Trace.advance]
  split <;> rfl

end SAP.Runtime
