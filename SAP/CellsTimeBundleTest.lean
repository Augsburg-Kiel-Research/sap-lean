/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBundle

@[expose] public section

/-! Testing each proposed reservation against the expiration times and the interval permissions. -/
namespace SAP.Runtime
open Cells


open Bundles
variable {S F : Type}

variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code F] [Code A]
    {e : Ω → R} {P : Ω → BundleSheet S F}
    {i : ∀ x, (P x).D.Label} {a : ∀ x, (P x).Arc}
    {v : ∀ x, (P x).Exp} {q : ∀ x, Option (P x).α} {c : ∀ x, Fin (P x).k}
    {s : ∀ x, (P x).Node} {b : ∀ x, (P x).Edge}

theorem HasBundles.takes (h : HasBundles e P)
    (hi : HasJob e (fun x => (P x).D) i) (hq : HasPick e P q)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (P x).bundles.takes (i x) (q x) (c x)) := by
  let r := read (fun x => (q x).toList) e (fun x => (P x).key)
  have he : Runs r (fun u => (P u.w).key u.item) := Runs.item _ _ _
  have hu : HasColumns r (fun u => (P u.w).bundles.covers (i u.w) u.item) :=
    h.covers Cursor.w (Runs.input _).fst hi.capture he
  apply (HasMaybe.elim hq (.const false) (fun x p => (P x).bundles.covers (i x) p (c x))
    (HasColumns.apply hu (i := fun u => c u.w) hc.capture)).congr
  intro x
  unfold Bundles.takes
  cases q x <;> rfl

theorem HasBundles.test (h : HasBundles e P)
    (hi : HasJob e (fun x => (P x).D) i)
    (ha : HasMarkArc e (fun x => (P x).toMarkSheet) a)
    (hv : HasExpiry e v) (hq : HasPick e P q) :
    Runs e (fun x => decide ((P x).bundles.test (P x).B.T (P x).M.network
      (v x) (i x) (a x) (q x))) := by
  let r := read (fun x => List.finRange (P x).k) e (fun _ i => i.val)
  have hh : HasBundles r (fun u => P u.w) := h.capture
  have he : HasMarkArc r (fun u => (P u.w).toMarkSheet) (fun u => a u.w) := ha.capture
  have ht : HasExpiry r (fun u => v u.w) := hv.capture
  have hc : Runs r (fun u => u.item.val) := Runs.item _ _ _
  have old := ht.apply (c := fun u => u.item) hc
  have lim := hh.marks.limit (c := fun u => u.item) he hc
  have use := hh.takes (c := fun u => u.item) hi.capture hq.capture hc
  have ok := hh.marks.allow (c := fun u => u.item) he hc
  have valid := ok.test.conj (old.leN (h.marks.board.first.apply hi).capture)
  unfold Bundles.test
  apply Runs.conj
  · apply h.marks.board.cols.forallFin
    exact old.leN lim
  · apply h.marks.board.cols.forallFin
    apply (use.negBool.or valid).congr
    intro u
    apply Bool.eq_iff_iff.mpr
    simp [Marks.network,imp_iff_not_or]

theorem HasBundles.options (h : HasBundles e P) (hi : HasJob e (fun x => (P x).D) i) :
    Scan e (fun x => none :: ((P x).bundles.choices (i x)).map some) (fun x => (P x).pick) := by
  apply Scan.cons _ (i := fun _ => none) (.const [])
  apply Scan.mapTo (h.choices id (Runs.input _) hi)
  exact (Runs.item _ _ _).single

end SAP.Runtime
