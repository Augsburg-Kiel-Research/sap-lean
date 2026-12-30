/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsActions
public import SAP.CellsProfit

@[expose] public section

/-!
# Realizing the selected outcome

The policy is allowed to use pairs outside the support of the
comparison. Membership and smallness below refer to the output alone.
-/

namespace SAP.Cells
open DSA.Machine.Boxing

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {I : Instance ι} {w lo : κ → ℚ} {η L : ℚ} {f : ι → Option κ}

theorem realize (tag : ι ↪ ℕ) (cs : List κ) (hcs : ∀ c, c ∈ cs)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 < L)
    (hw : ∀ c, 0 < w c) (hlo : ∀ c, 0 ≤ lo c) (htop : ∀ c, lo c + w c ≤ I.capacity)
    (hsep : ∀ c d, c ≠ d → lo c + w c ≤ lo d ∨ lo d + w d ≤ lo c)
    (hf : ∀ i c, f i = some c → I.height i ≤ delta η * w c)
    (hs : ∀ k, ∑ i ∈ tests I f k, scale I w L f i ≤ (1-2*η)*L) :
    ∃ y : ι → ℚ, I.Fits (assigned f) (fun i => (y i : ℝ)) ∧
      (∀ i c, f i = some c → lo c ≤ y i ∧ y i + I.height i ≤ lo c + w c) ∧
      fillAll (η,cs.map (fun c => ((lo c,w c),(members f c).map (item I.toInstance tag)))) =
        cs.map (fun c => (members f c).map (fun i => (tag i,y i))) ∧
      (∀ i, i ∈ (cs.map (members f)).flatten ↔ i ∈ assigned f) := by
  have g : Ready I η lo w (members f) f := by
    refine ⟨hw,hlo,htop,hsep,fun c => Finset.nodup_toList _,fun _ _ => mem_members,?_,?_⟩
    · exact fun c i hi => hf i c (mem_members.mp hi)
    · intro c t
      rw [members_load]
      exact all_slots I w f hw h1 hL hs c t
  refine ⟨_,g.fits hη h1 (fun i hi => (assigned_iff f i).mp hi),
    fun i c hi => g.in_cell hη h1 (mem_members.mpr hi),g.output tag hη h1 cs,?_⟩
  intro i
  simp [List.mem_flatten,hcs,assigned_iff]

end SAP.Cells
