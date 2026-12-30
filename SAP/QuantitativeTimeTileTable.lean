/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTileBits

@[expose] public section

/-! The time table runs for a polynomial number of rounds. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Turing.MultiTapeTM
variable {l : ∀ x, List (Tile (D x).Label)}

theorem Tiles.table (h : Tiles e D l) (hd : HasInput e D) {n : Ω → ℕ} (hn : Runs e n) :
    Tiles e D (fun x => Tile.table (D x).X (l x) (n x)) := by
  let s := fun x k => (Tile.table (D x).X (l x) k).map (tile (D x))
  let c := iterInput e n s
  let d := fun u : Lap n => D u.w
  have hc : Tiles c d (fun u => Tile.table (D u.w).X (l u.w) u.i) := Runs.prev
  have ht : Tiles c d (fun u => l u.w) := h.outer
  have he : HasInput c d := hd.outer
  have hstep : Runs c (fun u => s u.w (u.i+1)) := by
    refine Scan.mapTo ht (fun u => Tile.step (D u.w).X (Tile.table (D u.w).X (l u.w) u.i))
      (fun u => tile (D u.w)) ?_
    let k := read (fun u : Lap n => l u.w) c (fun u => tile (d u))
    have hh : Tiles k (fun u => d u.w)
        (fun u => Tile.table (D u.w.w).X (l u.w.w) u.w.i) := hc.capture
    exact hh.step he.capture Tiles.item
  have hb : Bound e (fun x => Sizes.total (Sizes.limit (D x) (l x)) (D x).ids.length (l x).length) := by
    have row : Bound e (fun x => Sizes.rowSize (Sizes.limit (D x) (l x)) (D x).ids.length) := by
      have p := ((PolyBounded.const 2).mul h.size).add (.const 1)
      exact p.add (p.add (hd.num.bound.mul
        (((PolyBounded.const 2).mul ((PolyBounded.const 3).add h.size)).add (.const 1))))
    exact (Scan.count h).bound.mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact hn.iter s (.const []) hstep hb (fun _ _ _ => Sizes.table _ _ _)

theorem Tiles.solve (h : Tiles e D l) (hd : HasInput e D) {n : Ω → ℕ} (hn : Runs e n) :
    HasAnswer e D (fun x => Tile.solve (D x).X (l x) (n x)) := by
  apply HasAnswers.best _ hd
  refine Scan.mapTo (h.table hd hn) (fun _ => Tile.a) _ ?_
  exact Tiles.item.jobs

end Low

end SAP.Runtime
