/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeCornerSearch
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Concrete weak trials

Each side of each exposed stack uses the fixed-profile algorithm on
an instance with duplicated labels. For interior tasks the same algorithm
runs over the list of reflected stacks.
-/
namespace SAP.Quantitative.Rows
open Finset Cells
attribute [local irreducible] Bands.weakSearch Long.menu

variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {r a : Answer ι}
    {m : ℕ} (T : Schedule X m)

theorem Bands.scaled {v : Finset ι} (ha : X.Valid a) (hv : Load X r v)
    (ho : Bands.Offered X r a v) {w : ℝ} (hw : 0 ≤ w) :
    w*(X.value a.tasks:ℝ) + oneSide*(w*(X.value v:ℝ)) ≤
      w*(X.value (Bands.weakSearch T r a).tasks:ℝ) := by
  have he := Rat.cast_le (K := ℝ) |>.mpr (Bands.weakSearch_bound T ha hv ho)
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at he
  unfold oneSide
  linarith only [mul_le_mul_of_nonneg_left he hw]

namespace Copies

def schedule (X : Instance ι) (r : Answer ι) :=
  Fixed.schedule (data X r) (univ.sort (· ≤ ·)) (sort_nodup _ _)
    (fun _ => (mem_sort _).mpr (mem_univ _))

def capTrial (X : Instance ι) (r : Answer ι) (c : Bool) :=
  project (Bands.weakSearch (schedule X r) (profile r c) (lift (stack X r)))

def capMenu (X : Instance ι) (r : Answer ι) := [capTrial X r true,capTrial X r false]

theorem cap_valid (hr : Flush X r) {a : Answer ι} (ha : a ∈ capMenu X r) : X.Valid a := by
  have h (c : Bool) : X.Valid (capTrial X r c) :=
    project_valid (Bands.weakSearch_valid (schedule X r) (profile r c) (lift_valid hr.stacked))
  simp only [capMenu,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · exact h true
  · exact h false

theorem cap_low (hr : Flush X r) {w : ℝ} (hw : 0 ≤ w)
    (hl : ∀ a ∈ capMenu X r, w*(X.value a.tasks:ℝ) ≤ 2+b) : LowScore X r w := by
  intro c v hv ho
  have hm : capTrial X r c ∈ capMenu X r := by cases c <;> simp [capMenu]
  have hh := hl _ hm
  rw [capTrial,project_value X (stack X r)] at hh
  exact (Bands.scaled (schedule X r) (lift_valid hr.stacked) hv ho hw).trans hh

end Copies

def weakMenu (r : Answer ι) (K : ℕ) :=
  Copies.capMenu X r ++ Copies.capMenu X (swapRows X r) ++
    (Long.menu X r K).map (Bands.weakSearch T r)

theorem weak_valid (hr : Flush X r) (K : ℕ) :
    X.Valid (X.best (weakMenu T r K)) := by
  apply X.best_valid
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · rcases List.mem_append.mp h with h | h
    · exact Copies.cap_valid hr h
    · exact Copies.cap_valid hr.swapRows h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  exact Bands.weakSearch_valid T r (Long.menu_valid hr K hc).1

theorem weak_low (hr : Flush X r) (K : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (hl : w*(X.value (X.best (weakMenu T r K)).tasks:ℝ) ≤ 2+b) :
    Copies.LowScore X r w ∧ Copies.LowScore X (swapRows X r) w ∧
    ∀ a u, a ∈ Long.menu X r K → Load X r u → Bands.Offered X r a u →
      w*(X.value a.tasks:ℝ) + oneSide*(w*(X.value u:ℝ)) ≤ 2+E := by
  have hb (a : Answer ι) (ha : a ∈ weakMenu T r K) : w*(X.value a.tasks:ℝ) ≤ 2+b :=
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (X.le_best ha)) hw).trans hl
  refine ⟨Copies.cap_low hr hw ?_,Copies.cap_low hr.swapRows hw ?_,?_⟩
  · exact fun a ha =>
      hb a (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ha))))
  · exact fun a ha =>
      hb a (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ha))))
  intro a u ha hu ho
  have he := Bands.scaled T (Long.menu_valid hr K ha).1 hu ho hw
  have hm := hb _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)))
  exact he.trans (hm.trans (by norm_num [b,E]))

end SAP.Quantitative.Rows
