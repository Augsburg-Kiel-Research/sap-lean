/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTiles
public import SAP.CellsTimeMaybe

@[expose] public section

/-! Finite records for a one-sided time path and its committed edge. -/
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

def tileKey (D : Source) : Tile D.Label ↪ TileCode where
  toFun := tile D
  inj' := by
    rintro ⟨l,r,⟨s,a⟩⟩ ⟨l',r',⟨t,b⟩⟩ h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    have he (i : D.Label) :
        (decide (i ∈ s),a i) = (decide (i ∈ t),b i) :=
      List.map_eq_map_iff.mp h i (D.all i)
    have hs : s = t := by
      ext i
      simpa using congrArg (· = true) (Prod.mk.inj (he i)).1
    have ha : a = b := funext fun i => (Prod.mk.inj (he i)).2
    rw [hs,ha]

def chainCode (D : Source) (l : List (Tile D.Label)) := l.map (tile D)
abbrev tip (D : Source) := singletonKey (tileKey D)
abbrev HasTip (e : Ω → R) (D : Ω → Source) (a : ∀ x, Option (Tile (D x).Label)) :=
  HasMaybe e (fun x => tile (D x)) a
abbrev Chains (e : Ω → R) (D : Ω → Source) (v : ∀ x, List (List (Tile (D x).Label))) :=
  Scan e v (fun x => chainCode (D x))

theorem HasTip.equal (h : HasTip e D a) (k : HasTip e D b) :
    Runs e (fun x => decide (a x = b x)) := by
  apply (Runs.equal h k).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (tip (D x)).injective.eq_iff (a := a x) (b := b x)

theorem Tiles.initial (hw : Tiles e D w) : HasTip e D (fun x => (w x).head?) := by
  apply (hw.take (.const 1)).congr
  intro x
  dsimp only
  cases w x <;> rfl

theorem Tiles.state (hw : Tiles e D w) (hb : HasTip e D b) :
    HasTip e D (fun x => Tape.state (b x) (w x)) :=
  HasMaybe.or hw.initial hb

theorem Chains.item :
    Tiles (read v e (fun x => chainCode (D x))) (fun u => D u.w) (fun u => u.item) :=
  Runs.item _ _ _

theorem Chains.choices (hv : Chains e D v) (hb : HasTip e D b) (ha : HasTip e D a) :
    Chains e D (fun x => Tape.choices (b x) (v x) (a x)) := by
  let c := read v e (fun x => chainCode (D x))
  have hh : HasTip c (fun u => D u.w) (fun u => b u.w) := hb.capture
  have hk : HasTip c (fun u => D u.w) (fun u => a u.w) := ha.capture
  exact Scan.filter hv _ ((Tiles.state Chains.item hh).equal hk)

end Low

end SAP.Runtime
