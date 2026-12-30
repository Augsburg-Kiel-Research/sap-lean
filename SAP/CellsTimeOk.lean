/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimePicks

@[expose] public section

/-! Checking the true scaled loads of the assignments, independently of the random thinning. -/
namespace SAP.Runtime
open Cells


open Fixed.Config

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}
    {l : ∀ x, History (D x).Label (k x)}
    {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}

theorem HasConfig.legal (h : HasConfig e D C) (hl : HasPicks e D l) :
    Runs e (fun x => decide ((l x).map Prod.fst).Nodup && (l x).all fun p => (C x).allowed p.1 p.2) := by
  let r := read l e (fun x => (D x).pick (k x))
  have hs : HasConfig r (fun u => D u.w) (fun u => C u.w) := h.capture
  have hi : HasJob r (fun u => D u.w) (fun u => u.item.1) := (Runs.input r).snd.fst
  have hc : Runs r (fun u => u.item.2.val) := (Runs.input r).snd.snd
  have ha := Scan.all hl (fun x p => (C x).allowed p.1 p.2)
    (hs.allowed (c := fun u : Cursor l => u.item.2) hi hc)
  exact hl.jobs.nodup.and ha

theorem HasConfig.lives (h : HasConfig e D C) (hl : HasPicks e D l)
    (hi : HasJob e D i) (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (C x).lives (l x) (c x,i x)) := by
  let r := read l e (fun x => (D x).pick (k x))
  have hs : HasConfig r (fun u => D u.w) (fun u => C u.w) := h.capture
  have hj : HasJob r (fun u => D u.w) (fun u => u.item.1) := (Runs.input r).snd.fst
  have hw : Runs r (fun u => u.item.2.val) := (Runs.input r).snd.snd
  have hz := hs.z (c := fun u => u.item.2) hj hw
  have he : Runs r (fun u => (c u.w).val) := hc.capture
  have test := (he.equal hw).conj (hj.active hi.start.capture)
  have hmap := Scan.map hl (fun x p => if (c x).val = p.2.val ∧
      (D x).X.Active p.1 ((D x).X.start (i x)) then (C x).z p.1 p.2 else 0)
    (test.branch hz (.const 0))
  apply hmap.sum.congr
  intro x
  rw [Fixed.Config.lives_sum]
  simp [Fixed.Config.active,Fin.ext_iff]

theorem HasConfig.ok (h : HasConfig e D C) (hl : HasPicks e D l) :
    Runs e (fun x => decide ((C x).ok (l x))) := by
  let xs := fun x => (D x).coords (k x)
  let r := read xs e (fun x => (D x).ref (k x))
  have hs : HasConfig r (fun u => D u.w) (fun u => C u.w) := h.capture
  have hi : HasJob r (fun u => D u.w) (fun u => u.item.2) := (Runs.input r).snd.snd
  have hv := hs.lives (l := fun u : Cursor xs => l u.w) (c := fun u : Cursor xs => u.item.1)
    hl.capture hi (Runs.input r).snd.fst
  have hb := ((Runs.const 1).sub ((Runs.const 2).mul h.eta)).mul h.tokens.cast
  have ht := Scan.all (h.data.coords h.cols)
    (fun x j => decide ((C x).lives (l x) j ≤ (1-2*(C x).η)*(C x).n)) (hv.le hb.capture)
  apply ((h.legal hl).and ht).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Fixed.Config.ok,Fixed.Config.legal,(D x).coords_cover]

end SAP.Runtime
