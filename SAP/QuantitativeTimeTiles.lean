/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeJobs

@[expose] public section

/-! Tile records, checks of the common frontier, and one transition of the time table. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

abbrev TileCode := ℚ × ℚ × Output

def tile (D : Source) (t : Tile D.Label) : TileCode :=
  (t.l,t.r,D.answer t.a)
abbrev HasTile (e : Ω → R) (D : Ω → Source) (t : ∀ x, Tile (D x).Label) :=
  Runs e (fun x => tile (D x) (t x))
abbrev Tiles (e : Ω → R) (D : Ω → Source) (ts : ∀ x, List (Tile (D x).Label)) :=
  Scan e ts (fun x => tile (D x))

variable {a : ∀ x, Answer (D x).Label} {t u : ∀ x, Tile (D x).Label} {z : Ω → ℚ}

theorem front (hd : HasInput e D) (h : HasAnswer e D a) (hz : Runs e z) :
    HasSet e (fun x => (D x).key.prodMap (Function.Embedding.refl ℚ))
      (fun x => Tile.front (D x).X (a x) (z x)) := by
  let s := fun x => (a x).tasks
  let v := fun x => (s x).filter (fun i => (D x).X.start i < z x ∧ z x < (D x).X.stop i)
  have hi : HasJob (visit e D s) (fun u => D u.w) (fun u => u.item) := Jobs.item
  have hv : Jobs e D v := HasSet.filter (tasks h hd) _
    ((hi.start.lt hz.capture).conj (hz.capture.lt hi.stop))
  have hj : HasJob (visit e D v) (fun u => D u.w) (fun u => u.item) := Jobs.item
  have ha : HasAnswer (visit e D v) (fun u => D u.w) (fun u => a u.w) := h.capture
  exact HasSet.image hv (fun x i => (i,(a x).addr i)) (hj.pair (ha.addr hj))

namespace HasTile

theorem jobs (h : HasTile e D t) :
    HasAnswer e D (fun x => (t x).a) := h.snd.snd

theorem charge (h : HasTile e D t) (hd : HasInput e D) :
    Runs e (fun x => Tile.pay (D x).X (t x)) := by
  have he := tasks h.jobs hd
  let s := fun x => (t x).a.tasks
  have hi : HasJob (visit e D s) (fun u => D u.w) (fun u => u.item) := Jobs.item
  exact Jobs.val (HasSet.filter he _ (h.fst.capture.le hi.start))

theorem follows (h : HasTile e D t) (g : HasTile e D u) (hd : HasInput e D) :
    Runs e (fun x => decide (Tile.Follows (D x).X (t x) (u x))) :=
  (h.snd.fst.equal g.fst).conj (HasSet.eq (front hd h.jobs h.snd.fst)
    (front hd g.jobs g.fst))

theorem glue (h : HasTile e D t) (g : HasTile e D u) (hd : HasInput e D) :
    HasTile e D (fun x => Tile.glue (t x) (u x)) :=
  h.fst.pair (g.snd.fst.pair (join hd h.jobs g.jobs))

end HasTile

variable {l : ∀ x, List (Tile (D x).Label)}

theorem Tiles.item :
    HasTile (read l e (fun x => tile (D x))) (fun u => D u.w) (fun u => u.item) :=
  Runs.item _ _ _

theorem Tiles.options (h : Tiles e D l) (hd : HasInput e D) (ht : HasTile e D t) :
    Tiles e D (fun x => Tile.options (D x).X (l x) (t x)) := by
  let c := read l e (fun x => tile (D x))
  have h₁ : HasTile c (fun u => D u.w) (fun u => t u.w) := ht.capture
  let g := fun x i => decide (Tile.Follows (D x).X (t x) i)
  have hf : Tiles e D (fun x => (l x).filter (g x)) :=
    h.filter g (h₁.follows Tiles.item hd.capture)
  let d := read (fun x => (l x).filter (g x)) e (fun x => tile (D x))
  have h₂ : HasTile d (fun u => D u.w) (fun u => t u.w) := ht.capture
  exact Scan.cons (hf.mapTo (fun x => Tile.glue (t x)) _
    (h₂.glue Tiles.item hd.capture)) ht

theorem Tiles.step (h : Tiles e D l) (hd : HasInput e D) (ht : HasTile e D t) :
    HasTile e D (fun x => Tile.step (D x).X (l x) (t x)) := by
  have ho := h.options hd ht
  have he := ho.maxRecord (fun x => Tile.pay (D x).X) (Tiles.item.charge hd.capture)
  apply (he.getD ht).congr
  intro x
  dsimp only [Tile.step]
  cases (Tile.options (D x).X (l x) (t x)).argmax (Tile.pay (D x).X) <;> rfl

end Low

end SAP.Runtime
