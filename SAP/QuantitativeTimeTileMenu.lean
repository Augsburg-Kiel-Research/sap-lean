/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTileSound

@[expose] public section

/-! Uniform tile enumeration for any fixed bound on the number of row guesses. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

abbrev Sets (e : Ω → R) (D : Ω → Source) (ls : ∀ x, List (Finset (D x).Label)) :=
  Scan e ls (fun x => pack (D x).key)

theorem Sets.item {l : ∀ x, List (Finset (D x).Label)} :
    Jobs (read l e (fun x => pack (D x).key)) (fun u => D u.w) (fun u => u.item) :=
  Runs.item _ _ _

theorem guesses (hd : HasInput e D) (k : ℕ) :
    Sets e D (fun x => Tile.guesses (ι := (D x).Label) k) :=
  Scan.subsets (a := fun x => (D x).key) (allJobs hd).sorted k

theorem Jobs.inner {s : ∀ x, Finset (D x).Label} (h : Jobs e D s)
    {l r : Ω → ℚ} (hl : Runs e l) (hr : Runs e r) :
    Jobs e D (fun x => Tile.inner (D x).X (s x) (l x) (r x)) :=
  HasSet.filter h _ ((hl.capture.le Jobs.item.start).conj (Jobs.item.stop.le hr.capture))

def HasStep (e : Ω → R) (D : Ω → Source) (f : ∀ x, Tile.Run (D x).Label) :=
  ∀ {Γ : Type 1} {A : Type} [Code A] (p : Γ → Ω) {z : Γ → A},
    Runs z (fun y => e (p y)) → ∀ {l r : Γ → ℚ} {t : ∀ y, Answer (D (p y)).Label},
      Runs z l → Runs z r → HasAnswer z (fun y => D (p y)) t →
      HasAnswer z (fun y => D (p y)) (fun y => f (p y) (l y) (r y) (t y))

theorem tile_menu (hd : HasInput e D) (k : ℕ)
    (f : ∀ x, Tile.Run (D x).Label) (hf : HasStep e D f) :
    Tiles e D (fun x => Tile.menu (D x).X k (f x)) := by
  let bs := fun x => Tile.boundaries (D x).X
  let gs := fun x => Tile.guesses (ι := (D x).Label) k
  have hb : Runs e bs := (ends hd).sorted
  have hg : Sets e D gs := guesses hd k
  refine Tiles.checked ?_ hd
  unfold Tile.raw
  apply Scan.bind hb.records
  let b := read bs e (fun _ x => x)
  have hc : Runs b (fun u => bs u.w) := hb.capture
  apply Scan.bind hc.records
  let c := read (fun u : Cursor bs => bs u.w) b (fun _ x => x)
  have hj : Sets c (fun u => D u.w.w) (fun u => gs u.w.w) := hg.capture.capture
  apply Scan.bind hj
  let d := read (fun u : Cursor (fun u : Cursor bs => bs u.w) => gs u.w.w) c
    (fun u => pack (D u.w.w).key)
  have hu : Sets d (fun u => D u.w.w.w) (fun u => gs u.w.w.w) := hj.capture
  have hs : Jobs d (fun u => D u.w.w.w) (fun u => u.item) := Sets.item
  apply Scan.mapTo hu
  let p := fun u : Cursor (fun u : Cursor (fun u : Cursor (fun u : Cursor bs =>
    bs u.w) => gs u.w.w) => gs u.w.w.w) => u.w.w.w.w
  have hl : Runs b (fun u => u.item) := Runs.slot
  have hr : Runs c (fun u => u.item) := Runs.slot
  exact hl.capture.capture.capture.pair (hr.capture.capture.pair
    (hf p (Runs.input e).capture.capture.capture.capture hl.capture.capture.capture
      hr.capture.capture (rows hd.capture.capture.capture.capture hs.capture Sets.item)))

theorem tile_run (hd : HasInput e D) (k : ℕ)
    (f : ∀ x, Tile.Run (D x).Label) (hf : HasStep e D f) :
    HasAnswer e D (fun x => Tile.run (D x).X k (f x)) :=
  (tile_menu hd k f hf).solve hd (HasSet.card (ends hd))

end Low

end SAP.Runtime
