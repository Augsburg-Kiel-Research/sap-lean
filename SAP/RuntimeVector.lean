/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePolicy

@[expose] public section

/-! # Coordinates, active pairs and the two coin multiplier vectors -/
namespace SAP.Runtime
open Cells Policy

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}


theorem HasInput.coords (h : HasInput e D) (hk : Runs e k) :
    Scan e (fun x => (D x).coords (k x)) (fun x => (D x).ref (k x)) := by
  let c := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hc : Runs c (fun u => u.item.val) := Runs.item _ _ _
  unfold Source.coords
  unfold List.product
  apply Scan.bind hk.finRange
  apply Scan.mapTo h.ids.capture
  exact hc.capture.pair (Runs.item _ _ _)

theorem HasInput.ones (h : HasInput e D) (hk : Runs e k) :
    Runs e (fun x => ((D x).coords (k x)).map fun j => ((D x).ref (k x) j,(1 : ℚ))) := by
  apply Scan.map (h.coords hk)
  exact (Runs.item _ _ _).pair (.const 1)

theorem HasConfig.vector (h : HasConfig e D C) (hi : HasJob e D i)
    (hc : Runs e (fun x => (c x).val)) (ok : ∀ x, (C x).allowed (i x) (c x)) (b : Bool) :
    Runs e (fun x => ((D x).coords (k x)).map fun j => ((D x).ref (k x) j,
      if j ∈ Fixed.Config.active (I := (D x).X) (i x) (c x) then
        Coin.factor (C x).η ((C x).z (i x) (c x)) b else 1)) := by
  let r := read (fun x => (D x).coords (k x)) e (fun x => (D x).ref (k x))
  have hj : HasJob r (fun u => D u.w) (fun u => u.item.2) := (Runs.input r).snd.snd
  have ht : HasJob r (fun u => D u.w) (fun u => i u.w) := hi.capture
  have hw : Runs r (fun u => u.item.1.val) := (Runs.input r).snd.fst
  have eq := hw.equal hc.capture
  have factor := (h.coin hi hc ok).factor b
  apply Scan.map (h.data.coords h.cols)
  apply Runs.pair (Runs.item _ _ _)
  apply ((eq.conj (ht.active hj.start)).branch factor.capture (.const 1)).congr
  intro u
  simp [Fixed.Config.active,Fin.ext_iff]

end SAP.Runtime
