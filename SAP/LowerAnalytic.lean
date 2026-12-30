/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerOrthant
public import SAP.LowerRemainder

@[expose] public section

/-! # Reduction to four-dimensional derivative identities and two scalar bounds

The hypotheses in `Enclosed` bound the value at the diagonal point
and the coefficient `lambda g`. We multiply both quantities by 10^20
so that all four endpoints are integers. The final game gap proof
uses the one-sided estimates proved in `SAP.LowerGaussian`.
-/

namespace SAP.Lower
noncomputable section

def diagonalPoint : Quad := fun _ => t
def lambda (g : Quad → Quad) := 1 - (∑ i, g diagonalPoint i) / 4

structure Enclosed (J : Quad → ℝ) (g : Quad → Quad) : Prop where
  qlo : 19779246487639266037 ≤ 10^20 * J diagonalPoint
  qhi : 10^20 * J diagonalPoint ≤ 19783174796496934205
  dlo : 62719793281395291078 ≤ 10^20 * lambda g
  dhi : 10^20 * lambda g ≤ 62722576574408166046

variable {J : Quad → ℝ} {g : Quad → Quad} {H : Quad → Fin 4 → Fin 4 → ℝ}

theorem Enclosed.bounds (hc : Enclosed J g) :
    19779/100000 < J diagonalPoint ∧ J diagonalPoint < 19784/100000 ∧
    62719/100000 < lambda g ∧ lambda g < 62723/100000 := by
  obtain ⟨hl,hu,hl',hu'⟩ := hc
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem Shape.interior (A : Shape J g H)
    (hq : (q₀ : ℝ) ≤ J diagonalPoint) (hl : 0 ≤ lambda g) (hu : lambda g ≤ slope) :
    Interior J (lambda g) := by
  refine ⟨hl,hu,?_,A.product_bound,fun _ h h' => A.taylor h h'⟩
  intro s hs hs'
  let x : Quad := fun _ => 0
  let v : Quad := fun _ => 1
  have he : ∀ a, along x v a = fun _ => a := by intro; ext;simp [along,x,v]
  have hc : ∀ a ∈ Set.Icc (0:ℝ) 1, InBox 0 (along x v a) := by
    intro a ha i
    rw [he];simpa using ha
  have hi : ∀ a ∈ Set.Ioo (0:ℝ) 1, inside (along x v a) := by
    intro a ha i
    rw [he];exact ha
  have ht : (t:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num [t]
  have hh := A.support x v (by simp [v]) hc hi ht s ⟨hs,hs'⟩
  have hd : along x v t = diagonalPoint := he _
  have hf : firstOrder g x v t = ∑ i, g diagonalPoint i := by
    rw [firstOrder,hd];simp [v]
  rw [hf,hd,he] at hh
  unfold line lambda
  linarith

theorem Shape.gap (A : Shape J g H) (hc : Enclosed J g)
    {ρ : ℚ} (hρ : 1 ≤ ρ) (hr : ρ < 1107412/1100819) : Game.Gap ρ := by
  obtain ⟨hq,_,hl,hu⟩ := hc.bounds
  have hp : (q₀:ℝ) ≤ J diagonalPoint := by norm_num [q₀];linarith
  have hd : lambda g ≤ slope := by norm_num [slope];linarith
  exact (A.interior hp (by linarith) hd).gap hρ hr

theorem Shape.gap_168 (A : Shape J g H) (hc : Enclosed J g) : Game.Gap (168/167) :=
  A.gap hc (by norm_num) (by norm_num)

end
end SAP.Lower
