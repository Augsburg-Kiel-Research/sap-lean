/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeShadowSource

@[expose] public section

/-! Row data and permissions of the enlarged instance from the original input. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Rows.Shadow
attribute [local instance] Path.Board.choiceOrder
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

variable {i : ∀ x, ShadowOrd (D x)}
    {k : ∀ x, (D x).Label → Bool} {b : ∀ x, Answer (ShadowOrd (D x))}


theorem HasShadow.get (hi : HasShadow e D i) :
    HasJob e D (fun x => Rows.Shadow.get (i x)) := by
  apply hi.snd.fst.congr
  intro x
  rcases Rows.Shadow.cases (i x) with ⟨j,hj⟩|⟨j,hj⟩ <;> dsimp only <;> rw [hj] <;> rfl

theorem HasShadow.row (hi : HasShadow e D i) :
    Runs e (fun x => (shadow (D x)).row (i x)) := by
  let src := fun x => (ofLex (ofLex (shadowEntry (D x) (i x))).2).2
  have hh : HasMaybe e (fun x => (D x).job) src := hi.snd.snd
  have hg := hh.elim (.const 0) (fun x => (D x).X.height) HasJobs.item.height
  have hv := (hi.fst.equal (.const 0)).branch hi.get.profit (.const 0)
  apply (hi.get.start.pair (hi.get.stop.pair ((hg.add hi.get.height).pair hv))).congr
  intro x
  dsimp only [src]
  rcases Rows.Shadow.cases (i x) with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj]
    change (_,_,(0:ℚ)+_,if (0:ℕ) = 0 then _ else _) = _
    rw [zero_add,ite_eq_left rfl]
    rfl
  · rw [hj]
    change (_,_,_,if (1:ℕ) = 0 then _ else _) = _
    rw [ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    rfl

theorem shadowInput (h : HasInput e D) :
    HasInput e (fun x => shadow (D x)) := by
  let c := read (fun x => (shadow (D x)).ids) e (fun x => shadowRecord (D x))
  have hi : HasShadow c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  exact h.capacity.pair (Scan.map (shadowList h) _ hi.row)

theorem shadowPermission (h : HasInput e D) (hk : HasTab e D k) :
    HasTab e (fun x => shadow (D x)) (fun x => allow (k x)) := by
  let c := read (fun x => (shadow (D x)).ids) e (fun x => shadowRecord (D x))
  have hi : HasShadow c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have ht : HasTab c (fun u => D u.w) (fun u => k u.w) := hk.capture
  exact Scan.map (shadowList h) _ (ht.apply hi.get)

end Low

end SAP.Runtime
