/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceCells
public import SAP.CellsTimePositionWeave
public import SAP.CellsTimeBundle

@[expose] public section

/-! Represent an explicit reservation by its side and its first and last cell indices. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)

abbrev Reservation := Bool × ℕ × ℕ

def reservation (t : ℕ) : Bundle t ↪ Reservation :=
  (Function.Embedding.refl Bool).prodMap ((⟨Fin.val,Fin.val_injective⟩ : Fin (count t) ↪ ℕ).prodMap (⟨Fin.val,Fin.val_injective⟩ : Fin (count t) ↪ ℕ))

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

abbrev HasReservation (e : Ω → R) {t : ℕ} (a : Ω → Bundle t) :=
  Runs e (fun x => reservation t (a x))

variable {a : Ω → Bundle t}

theorem HasReservation.first (h : HasReservation e a) (hp : Runs e p) :
    Runs e (fun x => start (p x) (a x).2.1) :=
  ((Runs.const margin).mul hp).add (h.snd.fst.cast.mul (hp.priceWidth t))

theorem HasReservation.last (h : HasReservation e a) (hp : Runs e p) :
    Runs e (fun x => stop (p x) (a x).2.2) :=
  (((Runs.const margin).mul hp).add (h.snd.snd.cast.mul (hp.priceWidth t))).add (hp.priceWidth t)

theorem HasReservation.uses (h : HasReservation e a) (hp : Runs e p) (c : Price.Place t) :
    Runs e (fun x => decide (Price.uses (p x) (a x) c)) :=
  ((Runs.const c.1).equal h.fst).conj (((h.first hp).lt (hp.priceStop c.2)).conj
    ((hp.priceStart c.2).lt (h.last hp)))

theorem HasJob.priceChoices (h : HasJob e D i) (hp : Runs e p) (t : ℕ) :
    Scan e (fun x => (Layer.bundles (p x) t (D x).X).choices (i x)) (fun _ => reservation t) := by
  let L : List (Bundle t) := [false,true] ×ˢ List.finRange (count t) ×ˢ List.finRange (count t)
  let d := read (fun _ => L) e (fun _ => reservation t)
  have hc : HasReservation d (fun u => u.item) := Runs.item _ _ _
  have hl : Scan e (fun _ => L) (fun _ => reservation t) := Runs.const _
  apply Scan.filter hl
  exact h.height.capture.le ((hc.last hp.capture).sub (hc.first hp.capture))

end SAP.Runtime
