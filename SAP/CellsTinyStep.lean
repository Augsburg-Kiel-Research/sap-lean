/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyTarget

@[expose] public section

/-! The second comparison propagates through a full recursive layer.
The preserved credit includes all higher layers and all gap rewards. -/
namespace SAP.Tiny.Layer
open Cells Finset
open Quantitative.Cutoff (e η n)

variable {ι : Type} {P : Classes ι} {m : ℕ} (T : Schedule P.X m)
    {a : ℕ} (g : ℤ) {w : ι → ℚ} {z : ι → Choice} {y : ι → ℝ}
    [DecidableEq ι] [Fintype ι]
    (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ ≤ 1/2^2000)
    (hz : Divided P z y) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (H : Table ι) (hh : Higher T P.r a g H)
    (upper : covers P T a (g+1) w H)

def step (T : Schedule P.X m) (g : ℤ) (hr : 2*P.r < P.X.capacity)
    (a : ℕ) (H : Table ι) : Table ι := fun l u => entry T P.r a g l u H hr.le

include hy ht hz ha hw hh upper in
theorem propagate : covers P T a g w (step T g hr a H) := by
  intro l u hle hu hlc huc
  let s := (current P a g).filter (contained T l u)
  let t := (tasks P a g).filter (contained T l u)
  let js := enumerate T z s
  let M := program T P.r a g l u H
  have hs (j : Mark ι) (hj : j ∈ js) :
      j.1 ∈ P.H ∧ 0 < P.residual j.1 ∧ mark P a j.1 = g ∧
      contained T l u j.1 ∧ j.2 = z j.1 := by
    obtain ⟨h,hz⟩ := (listed T z s j).mp hj
    obtain ⟨h,hr⟩ := mem_filter.mp h
    obtain ⟨hh,hp,he⟩ := mem_filter.mp h
    exact ⟨hh,hp,he,hr,hz⟩
  have ho : M.ordered js := by
    constructor
    · intro j hj
      obtain ⟨htall,hpos,hg,hc,he⟩ := hs j hj
      apply decide_eq_true
      exact ⟨hc,hpos,(Classes.mem_tall htall).2,hg,he.symm ▸ hz.allowed _ htall⟩
    · exact ordered T z s fun _ hi _ hj =>
        Classes.tall_separated hy hr (mem_filter.mp (mem_filter.mp hi).1).1
          (mem_filter.mp (mem_filter.mp hj).1).1
  have hc : credit T (target P a (g+1) w) l u + P.X.value s ≤ M.prize none js := by
    have h := prize_credit T P.r a g l u H (target P a (g+1) w) (clean P T) upper hu none js hlc huc
      (fun j hj => boundary hy hr T (hs j hj).1) ho.2 hle
      (fun j hj => (hs j hj).2.2.2.1)
      (fun j hj => avoids hy hr hw (mem_filter.mp ((listed T z s j).mp hj).1).1)
    rw [← profit T z s]
    exact h
  obtain ⟨x,A,hx,support⟩ := one_group_at hy hr ht ha hz g t (filter_subset _ _)
  have allow (i : ι) (c : Fin (palette P.r a g).card)
      (h : 0 < x i (index P.r a g c)) : M.offered js i c := by
    obtain ⟨hi,_,hfit⟩ := support i _ h
    obtain ⟨hit,hcontained⟩ := mem_filter.mp hi
    have his : i ∈ P.S := (mem_filter.mp (mem_filter.mp hit).1).1
    have hrest := Classes.mem_rest (mem_filter.mp (mem_filter.mp (mem_filter.mp his).1).1).1
    refine ⟨decide_eq_true ⟨hcontained,hrest.2⟩,?_,?_⟩
    · obtain ⟨j,hj,hg⟩ := (active hy hit).1
      obtain ⟨hH,hm⟩ := mem_filter.mp hj
      have hjs : j ∈ s := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hH,((active hy hit).2 _ hj).1,hg⟩,within_cut hlc huc hcontained hH hm⟩
      exact ⟨(j,z j),(listed T z s _).mpr ⟨hjs,rfl⟩,(M.hits_iff i _).mpr hm⟩
    · intro j hj hm
      obtain ⟨hH,_,_,_,hz'⟩ := hs j hj
      have h' := hfit.2 j.1 (mem_filter.mpr ⟨hH,(M.hits_iff i j).mp hm⟩)
      change decide (trial.right (index P.r a g c).val.2 ≤
        side P.X j (index P.r a g c).val.1) = true
      apply decide_eq_true
      rw [side,hz']
      exact h'
  have cmp := compare T P.r a g hr.le l u H js ho A allow
  rw [hx] at cmp
  obtain ⟨_,hentry⟩ := entry_spec T P.r a g l u H hr.le hh hle hu
  rw [step,hentry,credit_step]
  apply le_trans _ cmp
  exact add_le_add hc (by rw [factor,mul_assoc])

end SAP.Tiny.Layer
