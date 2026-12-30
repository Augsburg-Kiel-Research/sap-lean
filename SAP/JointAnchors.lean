/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointRound
public import SAP.JointVisible

@[expose] public section

/-! Input anchors for the comparison with small pair slack. Relative
increments of one height suffice when the intervening anchor may be
on the boundary of the original rectangle. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

def anchors (B : ℚ) (H : List ℚ) :=
  (0 :: H) ++ (H.flatMap fun b => H.flatMap fun h =>
    (List.range (⌈B⌉₊+2)).map (fun (n : ℕ) => b + (n:ℚ)*h)) ++ H.map (· / 2)

theorem anchor_count (B : ℚ) (H : List ℚ) :
    (anchors B H).length = H.length+1 + H.length*(H.length*(⌈B⌉₊+2)) + H.length := by
  simp only [anchors,List.length_append,List.length_cons,List.length_flatMap,List.length_map,
    List.length_range,List.map_const',List.sum_replicate_nat]

variable {H : List ℚ}

theorem anchor_zero (B : ℚ) (H : List ℚ) : 0 ∈ anchors B H :=
  List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

theorem anchor_base {b : ℚ} (hb : b ∈ H) : b ∈ anchors B H :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hb))

theorem anchor_half {h : ℚ} (hh : h ∈ H) : h/2 ∈ anchors B H :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,hh,rfl⟩)

theorem anchor_support {b h : ℚ} {u : ℝ} (hb : b ∈ H) (hh : h ∈ H) (hp : 0 < (h:ℝ))
    (hl : (b:ℝ) ≤ u) (hu : u+h ≤ (b:ℝ)+B*h) :
    ∃ c ∈ anchors B H, u ≤ (c:ℝ) ∧ (c:ℝ) ≤ u+h := by
  let k := ⌊(u-b)/h⌋₊
  have le : (k:ℝ)*h ≤ u-b :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hl) hp.le))
  have lt : u-b < ((k:ℝ)+1)*h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have he : k ≤ ⌈B⌉₊ := by
    have hc : (k:ℝ) ≤ B := le_of_mul_le_mul_right (by linarith only [hu,le,hp]) hp
    exact_mod_cast ((Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_natCast] :
      ((k:ℚ):ℝ) ≤ B)).trans (Nat.le_ceil _)
  refine ⟨b + ((k+1:ℕ):ℚ)*h,List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,hb,List.mem_flatMap.mpr
      ⟨_,hh,List.mem_map.mpr ⟨k+1,List.mem_range.mpr (by omega),rfl⟩⟩⟩)),?_⟩
  push_cast
  constructor <;> linarith only [le,lt]

theorem Pins.anchor (R : Pins P y D a B) (ids : List ι) (all : ∀ i, i ∈ ids)
    (hi : i ∈ deleted P y D B a) :
    ∃ b ∈ anchors B (ids.map P.X.height),
      inward P.X y a i ≤ (b:ℝ) ∧ (b:ℝ) ≤ inward P.X y a i + P.X.height i :=
  anchor_support (List.mem_map.mpr ⟨_,all (R.floor i),rfl⟩)
    (List.mem_map.mpr ⟨_,all i,rfl⟩) (P.X.height_pos i)
    (R.view.lower _ hi) (R.view.upper _ hi _ hi (R.pair _ hi).here)

end SAP.Joint
