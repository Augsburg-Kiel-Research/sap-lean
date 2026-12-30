/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTree
public import SAP.RuntimeScale
public import SAP.RuntimeSlots

@[expose] public section

/-! # Clocks and counter vectors, including repeated states -/
namespace SAP.Runtime
open Cells

abbrev RecordCode := Word × ℕ

namespace Clocks

def key : RecordState ↪ RecordCode where
  toFun s := (s.tree.encode,s.stop)
  inj' := by
    rintro ⟨q,n⟩ ⟨r,m⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    cases Tree.key.injective h₁
    cases h₂
    rfl

def vec {k : ℕ} (f : Fin k → RecordState) := List.ofFn fun i => key (f i)

def state (n m k : ℕ) : RecordState.State n m k ↪ List RecordCode where
  toFun s := vec s.val
  inj' := by
    intro x y he
    apply Subtype.ext
    funext i
    have eq := congrArg (fun l : List RecordCode => l[i.val]?) he
    simpa [vec] using eq

theorem cons {k : ℕ} (s : RecordState) (f : Fin k → RecordState) :
    vec (Fin.cons s f) = key s :: vec f := by
  simp [vec,List.ofFn_succ]

end Clocks

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R}
    {n m k : Ω → ℕ} {s : Ω → RecordState}
    {f : ∀ x, Fin (k x) → RecordState}

abbrev HasClock (e : Ω → R) (s : Ω → RecordState) :=
  Runs e (fun x => Clocks.key (s x))

abbrev HasClocks (e : Ω → R) {k : Ω → ℕ} (f : ∀ x, Fin (k x) → RecordState) :=
  Runs e (fun x => Clocks.vec (f x))

theorem HasClock.tree (h : HasClock e s) : HasTree e (fun x => (s x).tree) := h.fst

theorem HasClock.stop (h : HasClock e s) : Runs e (fun x => (s x).stop) := h.snd

theorem HasClocks.apply (h : HasClocks e f) {i : ∀ x, Fin (k x)}
    (hi : Runs e (fun x => (i x).val)) :
    HasClock e (fun x => f x (i x)) :=
  HasColumns.apply (f := fun x j => Clocks.key (f x j)) h (i := i) hi

theorem Runs.forallFin (h : Runs e k) (p : ∀ x, Fin (k x) → Prop) [∀ x, DecidablePred (p x)]
    (hp : Runs (read (fun x => List.finRange (k x)) e (fun _ i => i.val))
      (fun u => decide (p u.w u.item))) :
    Runs e (fun x => decide (∀ i, p x i)) :=
  (Scan.forallMem h.finRange p hp).congr fun _ => by simp

theorem HasClocks.valid (h : HasClocks e f) (hn : Runs e n) (hm : Runs e m) (hk : Runs e k) :
    Runs e (fun x => decide (∀ i, (f x i).tree.size ≤ n x ∧ (f x i).stop ≤ m x)) := by
  let c := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hc : HasClocks c (fun u => f u.w) := h.capture
  have v := hc.apply (i := fun u => u.item) (Runs.item _ _ _)
  apply hk.forallFin
  exact (v.tree.size.leN hn.capture).conj (v.stop.leN hm.capture)

theorem HasClocks.empty (h : Runs e k) :
    HasClocks e (fun x (_ : Fin (k x)) => RecordState.empty) := by
  apply h.columns
  exact Runs.const _

theorem HasClocks.cap (h : HasClocks e f) (hn : Runs e n) (hm : Runs e m) (hk : Runs e k) :
    Runs e (fun x => Clocks.state (n x) (m x) (k x)
      (RecordState.cap (n x) (m x) (k x) (f x))) := by
  apply ((h.valid hn hm hk).branch h (HasClocks.empty hk)).congr
  intro x
  simp only [RecordState.cap]
  split <;> rfl

theorem Runs.allTrees (h : Runs e n) (hb : Bound e (fun x => 2^(2*n x+1))) :
    Scan e (fun x => Counter.all (n x)) (fun _ => Tree.key) := by
  have len := ((Runs.const 2).times h).plus (.const 1)
  apply Scan.mapTo (len.words hb).records
  exact (h.capture.parsed Runs.slot).fst

theorem Runs.allClocks (h : Runs e n) (g : Runs e m) (hb : Bound e (fun x => 2^(2*n x+1))) :
    Scan e (fun x => RecordState.all (n x) (m x)) (fun _ => Clocks.key) := by
  let c := read (fun x => Counter.all (n x)) e (fun _ => Tree.key)
  have ht : HasTree c (fun u => u.item) := Runs.item _ _ _
  apply Scan.bind (h.allTrees hb)
  apply Scan.mapTo (g.capture.plus (.const 1)).range.records
  exact ht.capture.pair Runs.slot

theorem Runs.tuples (h : Runs e n) (g : Runs e m) (hb : Bound e (fun x => 2^(2*n x+1)))
    (d : ℕ) :
    Scan e (fun x => RecordState.tuples (n x) (m x) d) (fun _ => Clocks.vec) := by
  induction d with
  | zero => exact (Runs.const [[]]).congr fun _ => by simp [RecordState.tuples,Clocks.vec]
  | succ d ih =>
    let c := read (fun x => RecordState.tuples (n x) (m x) d) e (fun _ => Clocks.vec)
    have hc : HasClocks c (fun u => u.item) := Runs.item _ _ _
    have ht := h.allClocks g hb
    let r := read (fun u => RecordState.all (n u.w) (m u.w)) c (fun _ => Clocks.key)
    have hs : HasClock r (fun u => u.item) := Runs.item _ _ _
    simp only [RecordState.tuples]
    apply Scan.bind ih
    apply Scan.mapTo ht.capture
    exact (hs.cons hc.capture).congr fun _ => (Clocks.cons _ _).symm

theorem Runs.states (h : Runs e n) (g : Runs e m) (hb : Bound e (fun x => 2^(2*n x+1)))
    (d : ℕ) (hk : ∀ x, k x = d) :
    Scan e (fun x => RecordState.states (n x) (m x) (k x))
      (fun x => Clocks.state (n x) (m x) (k x)) := by
  have he : k = fun _ => d := funext hk
  subst k
  let c := read (fun x => RecordState.tuples (n x) (m x) d) e (fun _ => Clocks.vec)
  have hc : HasClocks c (fun u => u.item) := Runs.item _ _ _
  apply Scan.mapTo (h.tuples g hb d)
  exact hc.cap h.capture g.capture (.const _)

end SAP.Runtime
