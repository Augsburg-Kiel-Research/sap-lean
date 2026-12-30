/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionCompare

@[expose] public section

/-! The second comparison propagates through a full recursive layer.
The preserved credit includes all higher layers and all gap rewards. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny.Layer (Table room contained credit clean boundary)
open Quantitative.Cutoff (e η n σ)

variable {ι : Type} {P : Classes ι} {m : ℕ} (T : Schedule P.X m)
    {a : ℕ} (g : ℤ) {V : Finset ι} {A : Plan} {D : ι → Bool} {w : ι → ℚ} {z : ι → Choice} {y : ι → ℝ}
    [DecidableEq ι] [Fintype ι]
    (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ = σ)
    (hz : Divided P z y) (hs : Sides P y D) (hv : Eligible P V A y D) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (H : Table ι) (hh : Higher T P.r a g A H)
    (upper : covers P V T a (g+1) w H)

def step (T : Schedule P.X m) (g : ℤ) (hr : 2*P.r < P.X.capacity)
    (a : ℕ) (A : Plan) (H : Table ι) : Table ι := fun l u => entry T P.r a g A l u H hr.le

include hy ht hz hs hv ha hw hh upper in
theorem propagate : covers P V T a g w (step T g hr a A H) := by
  intro l u hle hu hlc huc
  let s := (current P a g).filter (contained T l u)
  let js := enumerate T z s
  let M := program T P.r a g l u H
  have spec (j : Mark ι) (hj : j ∈ js) :
      j.1 ∈ P.H ∧ 0 < P.residual j.1 ∧ mark P a j.1 = g ∧
      contained T l u j.1 ∧ j.2 = z j.1 := by
    obtain ⟨h,hz⟩ := (listed T z s j).mp hj
    obtain ⟨h,hr⟩ := mem_filter.mp h
    obtain ⟨hh,hp,he⟩ := mem_filter.mp h
    exact ⟨hh,hp,he,hr,hz⟩
  have ho : M.ordered js := by
    constructor
    · intro j hj
      obtain ⟨htall,hpos,hg,hc,he⟩ := spec j hj
      apply decide_eq_true
      exact ⟨hc,hpos,(Classes.mem_tall htall).2,hg,he.symm ▸ hz.allowed _ htall⟩
    · exact ordered T z s fun _ hi _ hj =>
        Classes.tall_separated hy hr (mem_filter.mp (mem_filter.mp hi).1).1
          (mem_filter.mp (mem_filter.mp hj).1).1
  have hc : credit T (target P V a (g+1) w) l u + P.X.value s ≤ M.prize none js := by
    have h := prize_credit T P.r a g l u H (target P V a (g+1) w) (clean P T) upper hu none js hlc huc
      (fun j hj => boundary hy hr T (spec j hj).1) ho.2 hle
      (fun j hj => (spec j hj).2.2.2.1)
      (fun j hj => avoids hy hr hv.sub hw (mem_filter.mp ((listed T z s j).mp hj).1).1)
    rw [← profit T z s]
    exact h
  have cmp := compare T H hy ht hz hs hv ha hr.le hlc huc ho
  obtain ⟨_,hentry⟩ := entry_spec T P.r a g A l u H hr.le hh hle hu
  rw [step,hentry,credit_step]
  apply le_trans _ cmp
  exact add_le_add_left hc _

end SAP.Position.Layer
