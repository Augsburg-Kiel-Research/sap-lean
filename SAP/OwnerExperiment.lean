/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerEvents
public import SAP.OwnerMass
public import SAP.LowerReveal

@[expose] public section

/-! Each experiment chooses a direction and marks owners independently.
Only two coordinates are needed for a particular request. -/
namespace SAP.Quantitative.Owner.Data
open Finset Price Tiny
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {A i j : ι}
    {t g : ℚ} {u : Finset ι}

open Lower (avg)
open Saturation.Sample (ind)
noncomputable section

variable [Fintype ι]

abbrev Draw (ι : Type) := Bool × (ι → Fin 50)

def turn (L : Line Q.X) (d : Bool) := if d then L else L.rev

def experiment (Q : Data ι) (L : Line Q.X) (c : Paint) (x : Draw ι) : Event Q c :=
  ⟨turn (Q := Q) L x.1,fun j => x.2 j = 0⟩

theorem marked_avg (j : ι) :
    (avg fun f : ι → Fin 50 => ind (f j = 0)) = 2/100 := by
  rw [avg.coordinate j (fun n : Fin 50 => ind (n = 0)),Saturation.Sample.single]
  norm_num [Saturation.Sample.price]

theorem survives_avg (j : ι) :
    (avg fun f : ι → Fin 50 => ind (¬ f j = 0)) = 98/100 := by
  have he (f : ι → Fin 50) : ind (¬f j = 0) = 1 - ind (f j = 0) := by
    by_cases h : f j = 0 <;> simp [ind,h]
  simp only [he,Saturation.Sample.sub,avg.const,marked_avg]
  norm_num

theorem both_avg (hne : j ≠ A) :
    (avg fun f : ι → Fin 50 => ind (f A = 0 ∧ ¬ f j = 0)) = (2/100)*(98/100) := by
  rw [← avg.update_coord A]
  have he (f : ι → Fin 50) (a : Fin 50) :
      ind (Function.update f A a A = 0 ∧ ¬ Function.update f A a j = 0) =
        ind (¬f j = 0) * ind (a = 0) := by
    by_cases h : f j = 0 <;> simp [Function.update_of_ne hne,ind,h]
  simp only [he,Saturation.Sample.mul,Saturation.Sample.single]
  rw [show (fun f : ι → Fin 50 => ind (¬f j = 0) * Saturation.Sample.price 50) =
    fun f => Saturation.Sample.price 50 * ind (¬f j = 0) from funext fun _ => mul_comm _ _,
    Saturation.Sample.mul,survives_avg]
  norm_num [Saturation.Sample.price]

theorem draw_avg (g : Draw ι → ℝ) :
    avg g = ((avg fun f => g (true,f)) + (avg fun f => g (false,f)))/2 := by
  rw [avg.prod]
  simp only [avg,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  ring

end
end SAP.Quantitative.Owner.Data
