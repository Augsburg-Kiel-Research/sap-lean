/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeRamp

@[expose] public section

/-! Forming the slope changes of all test plans directly from the input residual heights. -/
namespace SAP.Runtime
open Cells


open Position
open Quantitative.Cutoff (e)
variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {z : Ω → R} {D : Ω → Source} {V : Ω → Plan}
    {L : Ω → List ℚ} {q p : Ω → ℚ}

def Source.points (D : Source) (l : ℕ) (c : ℤ) :=
  D.ids.flatMap fun i =>
    let k := Tiny.level (D.X.capacity - D.X.height i)
    ((consecutive (k-7000) (k+7001)).filter fun j => decide (j % (l:ℤ) = c)).map Tiny.pow2

theorem Source.points_exact (D : Source) (b : Bool) (d l : ℕ) (c : ℤ)
    (hd : d ≤ 6432) (hl : (d:ℤ)+3 ≤ (l:ℤ)) :
    (D.points l c).toFinset = (plan D.X D.ids b d l c hd hl).scales := by
  ext t
  have hh (i : D.Label) (j : ℤ) :
      j ∈ consecutive (Tiny.level (D.X.capacity-D.X.height i)-7000)
          (Tiny.level (D.X.capacity-D.X.height i)+7001) ↔
      j ∈ Finset.Icc (Tiny.level (D.X.capacity-D.X.height i)-7000)
          (Tiny.level (D.X.capacity-D.X.height i)+7000) := by
    rw [← List.mem_toFinset,consecutive_set,Finset.mem_Ico,Finset.mem_Icc]
    omega
  simp only [points,List.mem_toFinset,List.mem_flatMap,List.mem_map,List.mem_filter,
    decide_eq_true_eq,hh,plan,nearby,Finset.mem_image,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,j,⟨hj,hc⟩,he⟩
    exact ⟨j,⟨⟨i,hi,hj⟩,hc⟩,he⟩
  · rintro ⟨j,⟨⟨i,hi,hj⟩,hc⟩,he⟩
    exact ⟨i,hi,j,⟨hj,hc⟩,he⟩

theorem HasInput.points (h : HasInput z D) (l : ℕ) (c : ℤ) :
    Runs z (fun x => (D x).points l c) := by
  let r := read (fun x => (D x).ids) z (fun x => (D x).job)
  have hi : HasJob r (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have k := (h.capacity.capture.sub hi.height).level
  have all := (k.subZ (.const 7000)).consecutiveZ (k.addZ (.const 7001))
  have hs := all.keep (fun _ j => decide (j % (l:ℤ) = c))
    ((Runs.slot.modZ (.const l)).equal (.const c))
  unfold Source.points
  apply Scan.flatMap h.ids
  apply hs.select
  exact Runs.slot.pow2

theorem HasInput.plan (h : HasInput z D) (b : Bool) (d l : ℕ) (c : ℤ)
    (hd : d ≤ 6432) (hl : (d:ℤ)+3 ≤ (l:ℤ)) :
    HasPlan z (fun x => Position.plan (D x).X (D x).ids b d l c hd hl) := by
  refine ⟨.const b,?_⟩
  intro Γ A _ p r k q hq
  exact hq.rampBend (.const (Position.unit d)) ((h.points l c).base (p := p) k)
    (fun x => (D (p x)).points_exact b d l c hd hl)

end SAP.Runtime
