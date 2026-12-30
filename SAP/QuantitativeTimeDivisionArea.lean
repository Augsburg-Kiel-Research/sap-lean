/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeDivision

@[expose] public section

/-! Enumerating the dissection regions with optional boundaries. -/
namespace SAP.Runtime
open Finset

open Quantitative Dissection
namespace Split
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {P : Ω → Division A}
    {s t : ∀ x, Region (P x).I} {r : ∀ x, Rule (P x).I}
    {l : ∀ x, List (Region (P x).I)} {row : ∀ x, Dissection.Row (P x).I}
    {i j : ∀ x, (P x).I}
variable {a b : ∀ x, Option (P x).I}
abbrev Wall (e : Ω → R) (P : Ω → Division A) (a : ∀ x, Option (P x).I) :=
  HasMaybe e (fun x => (P x).entry) a

theorem CanSplit.inside (h : CanSplit e P) (ha : Wall e P a) (hj : HasEntry e P j) :
    Runs e (fun x => decide ((P x).sep.low (a x) (j x))) ∧
    Runs e (fun x => decide ((P x).sep.high (a x) (j x))) := by
  let c := Runtime.read (fun x => (a x).toList) e (fun x => (P x).entry)
  have hi : HasEntry c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hk : HasEntry c (fun u => P u.w) (fun u => j u.w) := hj.capture
  obtain ⟨hl,hr⟩ := h.cmp Cursor.w (Runs.input c).fst hi hk
  constructor
  · apply (HasMaybe.elim ha (.const true)
      (fun x i => decide ((P x).sep.after i (j x))) hr).congr
    intro x
    apply Bool.eq_iff_iff.mpr
    cases a x <;> simp [Separator.low]
  · apply (HasMaybe.elim ha (.const true)
      (fun x i => decide ((P x).sep.before i (j x))) hl).congr
    intro x
    apply Bool.eq_iff_iff.mpr
    cases a x <;> simp [Separator.high]

variable [DecidableEq A]
theorem CanSplit.area (h : CanSplit e P) (hs : RegionOf e P s)
    (ha : Wall e P a) (hb : Wall e P b) :
    RegionOf e P (fun x => (P x).sep.area (s x) (a x) (b x)) := by
  let c := setRead s e (fun x => (P x).entry)
  have hc : CanSplit c (fun u => P u.w) := h.capture
  have hj : HasEntry c (fun u => P u.w) (fun u => u.item) := HasSet.item
  exact HasSet.filter hs _ ((hc.inside ha.capture hj).1.conj (hc.inside hb.capture hj).2)

theorem CanSplit.regions (h : CanSplit e P) (hs : RegionOf e P s) :
    Regions e P (fun x => (P x).sep.regions (s x)) := by
  let ids := fun x => Separator.indices (s x)
  let key := fun x => singletonKey (P x).entry
  have hl : Scan e ids (fun x => key x) := by
    refine Scan.cons (Scan.mapTo (Sorts.sorted h.sorted hs) _ _ ?_) (.const [])
    exact (Runs.item _ _ _).single
  let c := Runtime.read ids e (fun x => key x)
  have ha : Wall c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have h' : Scan c (fun u => ids u.w) (fun u => key u.w) := hl.capture
  let d := Runtime.read (fun u : Cursor ids => ids u.w) c (fun u => key u.w)
  have hd : CanSplit d (fun u => P u.w.w) := h.capture.capture
  have hb : Wall d (fun u => P u.w.w) (fun u => u.item) := Runs.item _ _ _
  exact Scan.bind hl _ _ (Scan.mapTo h' _ _ (hd.area hs.capture.capture ha.capture hb))

end Split

end SAP.Runtime
