/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTileTable

@[expose] public section

/-! Validity of a rational assignment checked using exact comparisons. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
attribute [local instance 2100] Finset.decidableDforallFinset
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

variable {a : ∀ x, Answer (D x).Label} {t : ∀ x, Tile (D x).Label}

theorem legal (hd : HasInput e D) (ha : HasAnswer e D a) :
    Runs e (fun x => decide (Tile.legal (D x).X (a x))) := by
  let s := fun x => (a x).tasks
  let c := visit e D s
  let d := fun u : Cursor (fun x => ordered (D x).key (s x)) => D u.w
  have hs := tasks ha hd
  have hi : HasJob c d (fun u => u.item) := Jobs.item
  have hb : HasAnswer c d (fun u => a u.w) := ha.capture
  have hv : Jobs c d (fun u => s u.w) := hs.capture
  unfold Tile.legal
  refine Runs.conj (HasSet.forallMem hs _ ((Runs.const 0).le (hb.addr hi)))
    (Runs.conj (HasSet.forallMem hs _ (((hb.addr hi).add hi.height).le hd.capacity.capture))
      (HasSet.forallMem hs _ (HasSet.forallMem hv _ ?_)))
  let z := visit c d (fun u => s u.w)
  have hj : HasJob z (fun u => d u.w) (fun u => u.item) := Jobs.item
  have hk : HasJob z (fun u => d u.w) (fun u => u.w.item) := hi.capture
  have hu : HasAnswer z (fun u => d u.w) (fun u => a u.w.w) := hb.capture
  exact (hk.eq hj).compl.imp ((hk.meet hj).imp
    ((((hu.addr hk).add hk.height).le (hu.addr hj)).disj
      (((hu.addr hj).add hj.height).le (hu.addr hk))))

theorem HasTile.sound (ht : HasTile e D t) (hd : HasInput e D) :
    Runs e (fun x => decide (Tile.Sound (D x).X (t x))) := by
  let s := fun x => (t x).a.tasks
  have hi : HasJob (visit e D s) (fun u => D u.w) (fun u => u.item) := Jobs.item
  have hm := HasSet.forallMem (tasks ht.jobs hd) (fun x i =>
    (D x).X.start i < (t x).r ∧ (t x).l < (D x).X.stop i)
    ((hi.start.lt ht.snd.fst.capture).conj (ht.fst.capture.lt hi.stop))
  apply ((ht.fst.lt ht.snd.fst).conj ((legal hd ht.jobs).conj hm)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Tile.legal_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.lt,h.valid,h.meet⟩⟩

theorem Tiles.checked {l : ∀ x, List (Tile (D x).Label)}
    (h : Tiles e D l) (hd : HasInput e D) :
    Tiles e D (fun x => (l x).filter fun t => decide (Tile.Sound (D x).X t)) :=
  Scan.filter h _ (Tiles.item.sound hd.capture)

end Low

end SAP.Runtime
