/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllersSolve
public import SAP.QuantitativeRouteMenu

@[expose] public section

/-!
# The polynomial menu of controller descriptions

A record consists only of a task label, a one- or two-task slack,
an input slot and a grid index. Both controllers of a tall task
use the same record, with complementary clearances.
-/
namespace SAP.Mixed.Menu
open Finset Cells Tiny
open Quantitative.Cutoff (e n)
open Quantitative.Path.Sweep (widths heights)

variable {ι : Type} [Fintype ι] (X : Instance ι) (r : ℚ)

def slots := insert r (widths X)

abbrev Item (m : ℕ) := ι × (slots X r) × Fin m × Choice

variable {X r} {m : ℕ}

def amount (v : Item X r m) := min r v.2.1.val
def cut (v : Item X r m) := trial.split (amount v) v.2.2.2
def tall (X : Instance ι) (r : ℚ) (i : ι) := X.capacity - X.height i ≤ r

instance (i : ι) : Decidable (tall X r i) := by unfold tall; infer_instance

def gap (d : Bool) (v : Item X r m) :=
  if d ∧ tall X r v.1 then amount v - cut v else cut v

def address (d : Bool) (v : Item X r m) :=
  if d ∧ ¬ tall X r v.1 then X.capacity - X.height v.1 - cut v else cut v

variable (T : Schedule X m) (r : ℚ) (hr : 0 ≤ r)

theorem amount_mem (v : Item X r m) : amount v ∈ slots X r := by
  rcases min_choice r v.2.1.val with h|h
  · rw [amount,h]; exact mem_insert_self _ _
  · rw [amount,h]; exact v.2.1.property

def controls : Controls ι (Item X r m) where
  cards := T.ids ×ˢ ((slots X r).attach.sort (· ≤ ·) ×ˢ
    (List.finRange m ×ˢ List.finRange (2*trial.n+1)))
  covered v := List.mem_product.mpr ⟨T.all v.1,List.mem_product.mpr
    ⟨(mem_sort _).mpr (mem_attach _ _),List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_finRange _⟩⟩⟩
  label := Prod.fst
  limit := amount
  witness v := v.2.2.1.val
  space d v := min (gap d v) (amount v)
  address := address
  slots := slots X r
  radius := r
  positive := hr
  listed := mem_insert_self _ _
  allowed := amount_mem r
  top _ := min_le_left _ _
  bound _ _ := min_le_right _ _

theorem sizes [LinearOrder ι] :
    (slots X r).card ≤ (Fintype.card ι+1)^2+2 ∧
    (controls T r hr).cards.length = T.ids.length * ((slots X r).card * (m * (2*n+1))) := by
  constructor
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (Quantitative.Path.Sweep.sizes X).2 _)
  · simp only [controls,List.length_product,length_sort,card_attach,List.length_finRange]
    rfl

theorem residual_mem (i : ι) : X.capacity - X.height i ∈ slots X r := by
  have hh : X.height i ∈ heights X := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
    ⟨(X.height i,0),mem_product.mpr ⟨hh,mem_insert_self _ _⟩,?_⟩))
  simp

/-- Rounding a single medium clearance costs at most one mesh step. -/
theorem round_medium {s : ℚ} {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ s) :
    ∃ j : Choice, e*s/2 ≤ trial.split s j ∧ trial.split s j ≤ s ∧
      (1-2*(e:ℝ))*u ≤ trial.split s j ∧
      (trial.split s j:ℝ) ≤ (1-2*(e:ℝ))*u + e*s := by
  have hg : (0:ℝ) < e := Rat.cast_pos.mpr trial.pos
  have hl : (e:ℝ) ≤ 1/32 := by simpa [trial] using Rat.cast_le (K := ℝ) |>.mpr trial.small
  rcases (hu.trans hv).eq_or_lt with he|hs
  · have hs' : s = 0 := by exact_mod_cast he.symm
    rw [hs',Rat.cast_zero] at hv
    exact ⟨⟨0,by omega⟩,by simp [Grid.split,hs',le_antisymm hv hu]⟩
  let a := (e:ℝ)*s/2
  let z := (1-2*(e:ℝ))*u
  have ha : 0 < a := by unfold a; positivity
  have hz : 0 ≤ z := mul_nonneg (by linarith) hu
  have he : (2*(trial.n:ℝ))*a = s := by
    have h : (trial.n:ℝ)*e = 1 := by exact_mod_cast (show (trial.n:ℚ)*e = 1 from trial.unit)
    unfold a
    linarith only [congrArg (· * (s:ℝ)) h]
  let i := ⌊z/a⌋₊
  have h₀ : (i:ℝ)*a ≤ z := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hz ha.le))
  have h₁ : z < ((i:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (z/a))
  have hu' : z + a ≤ s := by
    unfold z a
    linarith only [mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 1-2*e by linarith),mul_pos hg hs]
  have hi : i+1 ≤ 2*trial.n := by
    have : (i:ℝ)+1 ≤ 2*(trial.n:ℝ) := le_of_mul_le_mul_right (by linarith) ha
    exact_mod_cast this
  let j : Choice := ⟨i+1,by omega⟩
  have hj : (trial.split s j:ℝ) = ((i:ℝ)+1)*a := by simp [Grid.split,j,a,trial]
  have low : (e:ℝ)*s/2 ≤ trial.split s j := by
    rw [hj]; change a ≤ _
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ha.le]
  have high : (trial.split s j:ℝ) ≤ s := by rw [hj]; linarith only [h₀,hu']
  refine ⟨j,by exact_mod_cast low,by exact_mod_cast high,by rw [hj]; exact h₁.le,?_⟩
  rw [hj]
  change ((i:ℝ)+1)*a ≤ z + _
  linarith only [h₀,ha,show 2*a=(e:ℝ)*s by unfold a; ring]

end SAP.Mixed.Menu
