/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeData
public import SAP.QuantitativeTimeTileBits

@[expose] public section

/-! Reconstructing one tile from an arbitrarily chosen path. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

private theorem built {D : Source} (w l : List (Tile D.Label)) (hw : w ⊆ l)
    (hz : Time.build [] ∈ l) : Sizes.within D l (Time.build w) := by
  induction w with
  | nil => exact Sizes.member _ _ hz
  | cons i w ih =>
    have hh := Sizes.member D l (hw (show i ∈ i :: w from List.mem_cons_self))
    cases w with
    | nil => exact hh
    | cons j w =>
      exact Sizes.glue D l hh (ih (List.Subset.trans (List.subset_cons_self _ _) hw))

open Turing.MultiTapeTM

theorem Tiles.build (hw : Tiles e D w) (hd : HasInput e D) :
    HasTile e D (fun x => Time.build (w x)) := by
  have hz : HasTile e D (fun _ => Time.build []) :=
    (Runs.const 0).pair ((Runs.const 0).pair hd.skip)
  let l := fun x => Time.build [] :: w x
  have hl : Tiles e D l := Scan.cons hw hz
  let row := fun x (u : List (Tile (D x).Label)) =>
    (u.isEmpty,tile (D x) (Time.build u.reverse))
  let c := stepInput (fun x => (w x).reverse) e (fun x => tile (D x)) row
  have hc : HasInput c (fun u => D u.w) := hd.prior
  have hi : HasTile c (fun u => D u.w) (fun u => u.item) := Runs.current
  have hh : HasTile c (fun u => D u.w) (fun u => Time.build u.seen.reverse) := Runs.before.snd
  have he : Runs c (fun u => u.seen.isEmpty) := Runs.before.fst
  have hn : Runs c (fun u => row u.w (u.seen ++ [u.item])) := by
    apply ((Runs.const false).pair ((he.equal (.const true)).branch hi (hi.glue hh hc))).congr
    intro u
    simp only [row,List.reverse_append,List.reverse_singleton,List.singleton_append]
    cases h : u.seen.reverse with
    | nil =>
      have hz := List.reverse_eq_nil_iff.mp h
      rw [hz] at *
      rfl
    | cons i w' =>
      have hne : u.seen ≠ [] := by intro hf; simp [hf] at h
      simp [hne,Time.build]
  have hb : Bound e (fun x => Sizes.rowSize (Sizes.limit (D x) (l x)) (D x).ids.length) := by
    have p := ((PolyBounded.const 2).mul hl.size).add (.const 1)
    exact p.add (p.add (hd.num.bound.mul
      (((PolyBounded.const 2).mul ((PolyBounded.const 3).add hl.size)).add (.const 1))))
  have ht := Scan.fold (Scan.reverse hw) row ((Runs.const true).pair hz) hn
    ((PolyBounded.const 3).add hb)
  have hg : Runs e (fun x => row x (w x).reverse) := by
    apply ht
    intro x u hu
    have hs : List.Sublist u.reverse (w x) := by simpa using hu.reverse.sublist
    dsimp only [row]
    rw [bits_pair]
    refine Nat.add_le_add (by cases u.isEmpty <;> decide) (Sizes.row _ _ ?_)
    exact built _ _ (List.Subset.trans hs.subset (List.subset_cons_self _ _)) List.mem_cons_self
  apply hg.snd.congr
  intro x
  simp only [row,List.reverse_reverse]

end Low

end SAP.Runtime
