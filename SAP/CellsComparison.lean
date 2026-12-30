/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsThinning

@[expose] public section

/-!
# From a fractional comparison to a feasible set of tasks

A single rounded assignment suffices for all slots. Its fractional support
controls which tasks are permitted, while the separation of the cells
ensures the addresses computed independently are globally compatible.
The existence result below concerns the comparison only.
-/

namespace SAP.Cells
open Finset DSA.Box

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {I : Instance ι} {w lo : κ → ℚ} {η : ℚ} {x : ι → κ → ℚ}

noncomputable def members (f : ι → Option κ) (c : κ) := (univ.filter fun i => f i = some c).toList

omit [Fintype κ] [DecidableEq ι] in
@[simp] theorem mem_members {f : ι → Option κ} {c : κ} {i : ι} :
    i ∈ members f c ↔ f i = some c := by simp [members]

omit [Fintype κ] in
theorem members_load (f : ι → Option κ) (c : κ) (t : ℚ) :
    amount I.toInstance (members f c) t = Choices.load (demand I t) (some c) f := by
  rw [members,amount_finset,DSA.Instance.live,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases ht : I.Active i t <;> simp [Choices.contribution,demand,ht]

variable (A : Fractional I w η x) (hη : 0 < η) (h1 : η ≤ 1/32)
    (hlo : ∀ c, 0 ≤ lo c) (htop : ∀ c, lo c + w c ≤ I.capacity)
    (hsep : ∀ c d, c ≠ d → lo c + w c ≤ lo d ∨ lo d + w d ≤ lo c)

include A hlo htop hsep in
theorem Fractional.ready {f : ι → Option κ}
    (hs : ∀ i c, f i = some c → 0 < x i c)
    (hl : ∀ c t, Choices.load (demand I t) (some c) f ≤ budget η (w c)) :
    Ready I η lo w (members f) f := by
  refine ⟨A.positive,hlo,htop,hsep,fun c => nodup_toList _,fun _ _ => mem_members,?_,?_⟩
  · intro c i hi
    exact A.small i c (hs i c (mem_members.mp hi))
  · intro c t
    rw [members_load]
    exact hl c t

include A hη h1 hlo htop hsep in
theorem Fractional.packing :
    ∃ (f : ι → Option κ) (y : ι → ℚ),
      (∀ i c, f i = some c → 0 < x i c ∧ lo c ≤ y i ∧ y i + I.height i ≤ lo c + w c) ∧
      (∀ c t, amount I.toInstance (members f c) t ≤ (1-6*η)*w c) ∧
      I.Fits (assigned f) (fun i => (y i : ℝ)) ∧
      (1-9*η) * fractionalValue I x ≤ I.value (assigned f) := by
  obtain ⟨f,hs,hl,hp⟩ := A.thin hη h1
  have hb (c : κ) (t : ℚ) : Choices.load (demand I t) (some c) f ≤ budget η (w c) :=
    (hl c t).trans (mul_le_mul_of_nonneg_right (by linarith : 1-6*η ≤ 1-2*η)
      (A.positive c).le)
  have g := A.ready hlo htop hsep hs hb
  refine ⟨f,addresses I η lo w (members f) f,?_,?_,
    g.fits hη h1 (fun i hi => (assigned_iff f i).mp hi),hp⟩
  · intro i c hi
    exact ⟨hs i c hi,g.in_cell hη h1 (mem_members.mpr hi)⟩
  · intro c t
    rw [members_load]
    exact hl c t

end SAP.Cells
