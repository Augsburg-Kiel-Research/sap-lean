/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePicks

@[expose] public section

/-! Turning accepted picks into one instance of the tagged DSA packing routine per cell. -/
namespace SAP.Runtime
open Cells


open Fixed.Config

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}
    {l : ∀ x, History (D x).Label (k x)}
    {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}

variable {B : ∀ x, Board (D x).X (m x) (k x)}

theorem HasPicks.group (hl : HasPicks e D l) (hn : ∀ x, ((l x).map Prod.fst).Nodup)
    (ht : HasJobs e D (fun x => (B x).T.ids)) (hc : Runs e (fun x => (c x).val)) :
    HasJobs e D (fun x => (B x).group (assigns (l x)) (c x)) := by
  let r := read (fun x => (B x).T.ids) e (fun x => (D x).job)
  have hh : HasPicks r (fun u => D u.w) (fun u => l u.w) := hl.capture
  apply Scan.filter ht
  apply (hh.mem (c := fun u => c u.w) HasJobs.item hc.capture).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,pair_iff (hn u.w)]

theorem HasConfig.boxData (h : HasConfig e D C) (ht : ∀ x, (C x).T = (B x).T)
    (hw : ∀ x, (C x).width = (B x).width) (hb : HasColumns e (fun x => (B x).lo))
    (hl : HasPicks e D l) (ho : ∀ x, (C x).ok (l x)) :
    HasBoxes e D (fun x => List.finRange (k x)) (fun x => (B x).lo)
      (fun x => (B x).width) (fun x => (B x).group (assigns (l x))) := by
  let r := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hs : HasPicks r (fun u => D u.w) (fun u => l u.w) := hl.capture
  have hc : Runs r (fun u => u.item.val) := Runs.item _ _ _
  have ids : HasJobs e D (fun x => (B x).T.ids) := h.ids.congr fun x => by simp only [ht]
  have hw' : HasColumns e (fun x => (B x).width) := h.width.congr fun x => by simp only [hw]
  have g := hs.group (B := fun u => B u.w) (c := fun u => u.item)
    (fun u => (ho u.w).1.1) ids.capture hc
  apply Scan.map h.cols.finRange
  exact g.boxData (HasColumns.apply (e := r) (f := fun u => (B u.w).lo) hb.capture (i := fun u => u.item) hc)
    (HasColumns.apply (e := r) (f := fun u => (B u.w).width) hw'.capture (i := fun u => u.item) hc)

theorem HasConfig.boxed (h : HasConfig e D C) (ht : ∀ x, (C x).T = (B x).T)
    (hw : ∀ x, (C x).width = (B x).width) (hb : HasColumns e (fun x => (B x).lo))
    (hp : ∀ x, (B x).Bounds) (hl : HasPicks e D l) (ho : ∀ x, (C x).ok (l x)) :
    HasAnswer e D (fun x => ⟨assigned (assigns (l x)),addresses (D x).X (C x).η
      (B x).lo (B x).width ((B x).group (assigns (l x))) (assigns (l x))⟩) :=
  (h.boxData ht hw hb hl ho).answer h.data h.eta
    (fun x => (C x).accuracy) (fun x => (C x).upper)
    (fun x => (B x).prepared (hp x) (hw x) (ho x)) (fun _ => List.mem_finRange)

end SAP.Runtime
