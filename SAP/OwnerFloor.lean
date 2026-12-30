/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OwnerMass
public import SAP.OwnerFees

@[expose] public section

namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

theorem ready_side {P : Classes ι} {y : ι → ℝ} {D : ι → Bool}
    (hy : P.X.Fits P.s y) (hd : Position.Sides P y D) (hr : 2*P.r < P.X.capacity)
    (hp : 0 < P.X.value P.s) (h : (P.mass hp).Near) (hh : 1/2^32 < (P.mass hp).H)
    (hs : (P.mass hp).S ≤ (P.mass hp).H + 100*Quantitative.b)
    (hc : Losses P y D)
    (sat : ∀ a, wt P (Saturation.J P y D a) - wt P (Saturation.T P y D a) ≤
      sideError (P.mass hp).H) :
    ∃ a : Bool, Ready ⟨P,y,D,a,hy,hd,hr⟩ hp := by
  obtain ⟨a,ha⟩ : ∃ a : Bool, wt P (Saturation.J P y D (!a)) ≤ wt P (Saturation.J P y D a) := by
    rcases le_total (wt P (Saturation.J P y D true)) (wt P (Saturation.J P y D false)) with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  exact ⟨a,ready _ hp h hh hs ha hc.tall hc.neighbors hc.pairs sat⟩

end SAP.Quantitative.Owner.Data
