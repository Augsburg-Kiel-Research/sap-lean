/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterGain
public import SAP.ThirdAlgorithm

@[expose] public section

/-! The two candidate tables implement all eight choices in the
preliminary comparison. The band parity and the edge are used only
to exhibit a good solution in one of the tables. -/
namespace SAP.Quantitative.Cutoff
open Contact Contact.Drawing Dissection

theorem outerScale : 2^3206 * σ < shortCutoff := by
  have h : σ ≤ Position.unit (3206+1+3701) :=
    Position.unit_anti (by norm_num : 3206+1+3701 ≤ (2:ℕ)^223)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Position.unit_add,Position.unit_add,← mul_assoc,← mul_assoc,Position.unit,← mul_pow]
  apply mul_lt_of_lt_one_left (Position.unit_pos 3701)
  norm_num [Position.unit]

variable {ι : Type} (X : Instance ι) (k : ℕ) (ids : List ι)
    {s : Finset ι} {y : ι → ℝ} {D : ι → Bool} {a far col : Bool} {r : Finset ι}

theorem outerGeometry (hy : X.Fits s y) : Outer.Geometry (classes X k s) y := by
  obtain ⟨hr,hm,hr'⟩ := third_params X k s
  exact ⟨hy,(Rat.cast_pos (K := ℝ)).mp (by change (0:ℝ) < σ; rw [cast_σ]; exact sigma_pos),
    hr,hr',hm,outerScale⟩

def outerWidth (k : ℕ) (g : Limits) := widthBound k g + g.sides * Outer.limit

theorem outerWidth_eq (g : Limits) :
    outerWidth k g = 1 + g.sides * (rate X.capacity (limitHeight X k) σ + Outer.limit) := by
  rw [outerWidth,width_eq,Nat.mul_add,Nat.add_assoc]

def outerLimits (W K : ℕ) : Limits :=
  ⟨K,(W+2)^4,((W+1)+1)*(W+2)^8,W+1⟩

variable [Fintype ι] [DecidableEq ι] (W K : ℕ) (tag : ι ↪ Fin (Fintype.card ι))

def outerTable (far : Bool) :=
  let g := outerLimits W K
  Outer.solve (Outer.list X ids σ (limitHeight X k) g.depth (q X k)) tag
    far g.windows ((W+2)^8) g.degree (outerWidth k g)

def outerOutputs :=
  [outerTable X k ids W K tag false, outerTable X k ids W K tag true]

theorem outer_mem (far : Bool) : outerTable X k ids W K tag far ∈ outerOutputs X k ids W K tag := by
  cases far <;> simp [outerOutputs]

theorem outer_valid (z : Answer ι) (hz : z ∈ outerOutputs X k ids W K tag) : X.Valid z := by
  simp only [outerOutputs,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl|rfl <;> exact Outer.valid _ _ _ _ _ _ _

theorem outerRecovery {l u : Finset ι} (all : ∀ i, i ∈ ids) (hy : X.Fits s y)
    (h : Outer.Chosen (classes X k s) y l u far col)
    (hl : Narrow X s y (classes X k s).r σ l)
    (hu : Narrow X s (reflect X y) (classes X k s).r σ u)
    (tl : Trim X l y σ e K) (tu : Trim X u (reflect X y) σ e K)
    (dis : Dissections ((W+2)^4) ((W+2)^8) (W+1) (e/4)) :
    (1-e)^2*Outer.benchmark (classes X k s) l u ≤ X.value (outerTable X k ids W K tag far).tasks := by
  exact Outer.Chosen.recover (P := ⟨X,s,limitHeight X k,σ*(band k*X.capacity),σ⟩)
    (q := q X k) (cap := outerWidth k (outerLimits W K)) h (outerGeometry X k hy)
    (trial k X.cap_pos).1.medium (trial k X.cap_pos).1.count (by norm_num [e,n])
    (by norm_num [e,n]) hl hu tl tu ids all tag dis (outerWidth_eq X k (outerLimits W K)).symm.le

end SAP.Quantitative.Cutoff
