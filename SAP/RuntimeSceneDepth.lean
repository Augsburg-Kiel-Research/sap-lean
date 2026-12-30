/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneTiles
public import SAP.CellsSweepFinal

@[expose] public section

/-! # Signed rank endpoints and the exact bottom-up iteration count -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


open Finset
variable {E : ∀ x, List (Scene.Step (D x).Label (m x))}
    {b : ∀ x, Scene.Step (D x).Label (m x)}
    {t : ∀ x, Scene.Record (D x).Label}
    {rs : ∀ x, List (Scene.Record (D x).Label)}
    {r : ∀ x, Scene.Region (D x).Label}
    {f : ∀ x, Scene.Frame (D x).Label}
    {F : ∀ x, Scene.Parcel (D x).Label}
    {g : Ω → ℤ} {v w : Ω → ℚ} {flag : Ω → Bool}


private theorem min_head (s : Finset ℤ) (hs : s.Nonempty) :
    ((ordered (Function.Embedding.refl ℤ) s).filter
      (fun z => decide (∀ t ∈ s, z ≤ t))).headD 0 = s.min' hs := by
  let l := (ordered (Function.Embedding.refl ℤ) s).filter (fun z => decide (∀ t ∈ s, z ≤ t))
  have hi : s.min' hs ∈ l := List.mem_filter.mpr
    ⟨(mem_ordered _ _ _).mpr (min'_mem _ _),decide_eq_true fun _ ht => min'_le _ _ ht⟩
  change l.headD 0 = _
  cases he : l with
  | nil => rw [he] at hi; contradiction
  | cons z zs =>
    have hz : z ∈ l := by rw [he]; exact List.mem_cons_self
    obtain ⟨ht,hh⟩ := List.mem_filter.mp hz
    exact le_antisymm (of_decide_eq_true hh _ (min'_mem s hs)) (min'_le _ _ ((mem_ordered _ _ _).mp ht))

theorem HasScene.numbers (h : HasScene e D J) :
    Low.Rationals e (fun x => (J x).numbers) := by
  let c := setRead (fun x => (univ : Finset (D x).Label)) e (fun x => (D x).key)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasSet.item
  exact h.scalars.union ((Low.allJobs h.data).image (fun x => (D x).X.height) hi.height)

theorem HasScene.baseRanks (h : HasScene e D J) :
    HasSet e (fun _ => Function.Embedding.refl ℤ) (fun x => (J x).baseRanks) := by
  apply h.numbers.image
  exact Runs.rank HasSet.item h.shift.capture

theorem HasScene.top (h : HasScene e D J) : Runs e (fun x => (J x).top) :=
  (h.radius.rank h.shift).addZ (.const 1)

theorem HasScene.bottom (h : HasScene e D J) : Runs e (fun x => (J x).bottom) := by
  let c := setRead (fun x => (J x).baseRanks) e (fun _ => Function.Embedding.refl ℤ)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have ht : Runs c (fun u => u.item) := HasSet.item
  have hn := h.baseRanks.scan.filter (fun x z => decide (∀ t ∈ (J x).baseRanks, z ≤ t))
    (hc.baseRanks.forallMem _ (ht.capture.leZ HasSet.item))
  apply Runs.subZ _ (.const 1)
  apply (hn.headD (.const 0)).congr
  intro x
  simp only [Function.Embedding.coe_refl,List.map_id_fun]
  exact min_head _ _

theorem HasScene.depth (h : HasScene e D J) :
    Runs e (fun x => (J x).depth) :=
  (h.top.subZ (h.bottom.addZ (.const 1))).toNat

def sweepRanks {ι : Type} {X : Instance ι} [Fintype ι] {m : ℕ} (J : Scene.Job X m) :=
  (List.range (J.depth+1)).map fun (i : ℕ) => J.top - (i:ℤ)

theorem HasScene.sweepRanks (h : HasScene e D J) :
    Runs e (fun x => Runtime.sweepRanks (J x)) := by
  unfold Runtime.sweepRanks
  exact (h.depth.plus (.const 1)).range.select (fun x i => (J x).top - (i:ℤ))
    (h.top.capture.subZ Runs.slot.intCast)

end SAP.Runtime
