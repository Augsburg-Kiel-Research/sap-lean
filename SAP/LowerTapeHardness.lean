/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeReduction

@[expose] public section

/-! # The NP-hardness implication

The external input is the bipartite Unique Games theorem in the form
`UniqueGames`. All maps after this input are polynomial-time multitape
computations. Neither the alphabet nor the number of tapes is permitted
to depend on the input word.
-/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM

/-- The verifier characterization of NP with certificates of a prescribed
polynomial length, as in `Cslib.Complexity.mem_NP`. -/
def InNP {α : Type} (E : α ↪ List Bool) (A : Set α) : Prop :=
  ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd E encBits) encBool ∧
      ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (E a).length ∧ V (a,w) = true

/-- Polynomial many-one hardness of the pair of promises. -/
def NPHard {β : Type} (F : β ↪ List Bool) (Y N : β → Prop) : Prop :=
  ∀ (α : Type) (E : α ↪ List Bool) (A : Set α), InNP E A →
    ∃ r : α → β, ComputableInPolyTime r E F ∧
      (∀ a, a ∈ A → Y (r a)) ∧ (∀ a, a ∉ A → N (r a))

theorem NPHard.transfer {β γ : Type} {F : β ↪ List Bool} {Y N : β → Prop}
    {H : γ ↪ List Bool} {Y' N' : γ → Prop} (h : NPHard F Y N)
    {g : β → γ} (hg : ComputableInPolyTime g F H)
    (hs : ∀ b, (Y b → Y' (g b)) ∧ (N b → N' (g b))) : NPHard H Y' N' := by
  intro α E A hA
  obtain ⟨r,hr,hy,hn⟩ := h α E A hA
  exact ⟨g ∘ r,hg.comp hr,fun a ha => (hs _).1 (hy a ha),fun a ha => (hs _).2 (hn a ha)⟩

/-- The bipartite Unique Games theorem used in the hardness transfer.
Each edge occurs in one adjacency list and has unit weight. The alphabet
can depend on both error tolerances. -/
def UniqueGames : Prop :=
  ∀ (α : ℚ) (β : ℝ), 0 < α → 0 < β →
    ∃ l : ℕ, 0 < l ∧ NPHard (sourceCode l) (High α) (Low β)

theorem hard_of_separation (ug : UniqueGames) {ρ ξ : ℚ} (hs : Separates ρ ξ) :
    NPHard queryCode (Yes ρ) No := by
  obtain ⟨s,k,α,β,ha,hb,h⟩ := reduction hs
  obtain ⟨l,hl,hh⟩ := ug α β ha hb
  exact hh.transfer (h l hl).1 (h l hl).2

theorem hard_168 (ug : UniqueGames) : NPHard queryCode (Yes (168/167)) No :=
  hard_of_separation ug separates_168

def RealYes (ρ : ℝ) (q : Query) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : SAP.Instance ι), Restricted X ∧ Presents X q.1 ∧
    ∃ z, X.Feasible z ∧ ρ*q.2 < X.value z

theorem real_disjoint {q : Query} {ρ : ℝ} (hρ : 1 ≤ ρ) (hy : RealYes ρ q) (hn : No q) : False := by
  obtain ⟨_,_,X,_,hx,s,hs,hv⟩ := hy
  obtain ⟨_,_,Y,_,hy,hu⟩ := hn
  obtain ⟨t,ht,he⟩ := hx.transfer hy hs
  have hq : 0 ≤ (q.2 : ℝ) := Rat.cast_nonneg.mpr ((Y.value_nonneg t).trans (hu t ht))
  exact (not_lt.mpr ((Rat.cast_le.mpr (he.ge.trans (hu t ht))).trans
    (le_mul_of_one_le_left hq hρ))) hv

theorem real_yes {q : Query} {ρ : ℝ} {r : ℚ} (hρ : 1 ≤ ρ) (hr : ρ ≤ r)
    (h : Yes r q) : RealYes ρ q := by
  obtain ⟨ι,f,X,hx,hp,z,hz,hv⟩ := h
  refine ⟨ι,f,X,hx,hp,z,hz,?_⟩
  rcases le_or_gt 0 (q.2 : ℝ) with ht|ht
  · have hh := (Rat.cast_lt (K := ℝ)).mpr hv
    rw [Rat.cast_mul] at hh
    exact (mul_le_mul_of_nonneg_right hr ht).trans_lt hh
  · exact (mul_neg_of_pos_of_neg (zero_lt_one.trans_le hρ) ht).trans_le
      (Rat.cast_nonneg.mpr (X.value_nonneg z))

/-- The full factor range, including irrational factors. The extra threshold
uses rational arithmetic even when the target approximation factor is real. -/
theorem hard (ug : UniqueGames) {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819) :
    NPHard queryCode (RealYes ρ) No := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hu
  have hl : 1 ≤ r := by exact_mod_cast hρ.trans hr.le
  have hh : r < 1107412/1100819 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa using hr'
  obtain ⟨ξ,hs⟩ := separates_below hl hh
  exact (hard_of_separation ug hs).transfer ComputableInPolyTime.id'
    (fun _ => ⟨real_yes hρ hr.le,id⟩)

end SAP.Lower.Tape
