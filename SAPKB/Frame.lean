/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Embedding

@[expose] public section

namespace SAP.Contact.Drawing.KB
open Finset Lax610153.Ranking Lax610153.Regions Lax610153.Definitions
noncomputable section
open scoped Classical
variable (E : Finset ℚ)

def limit := 2*(E.card:ℝ)+2
theorem limit_pos : 0 < limit E := by unfold limit; positivity
def outer : Box ℝ := ⟨⟨-1,limit E⟩,⟨-1,limit E⟩⟩
def margin : Cell :=
  ⟨-2,limit E+1,-2,limit E+1,by linarith [limit_pos E],by linarith [limit_pos E]⟩

theorem surrounds (w : Window) : closed (expand E w) ⊆ interior (boxSet (outer E)) := by
  have bound (z : ℝ) (s : SAP.Dissection.Span)
      (hz : z ∈ Set.Icc ((segment E s).lo:ℝ) (segment E s).hi) :
      z ∈ Set.Ioo (-1) (limit E) := by
    have le : slot E s.hi ≤ E.card := card_filter_le _ _
    have hl := Nat.cast_le (α := ℝ) |>.mpr le
    constructor
    · exact lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _) : (-1:ℝ) < ((segment E s).lo:ℝ)) hz.1
    · apply lt_of_le_of_lt hz.2
      simp only [segment,limit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      linarith
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
  exact fun z hz => ⟨bound _ w.x hz.1,bound _ w.y hz.2⟩

theorem bigger : boxSet (outer E) ⊆ (margin E).core := by
  intro z hz
  have sub : Set.Icc (-1:ℝ) (limit E) ⊆ Set.Ioo (-2:ℝ) (limit E + 1) :=
    fun x h => ⟨lt_of_lt_of_le (by norm_num) h.1,h.2.trans_lt (lt_add_one _)⟩
  exact ⟨sub hz.1,sub hz.2⟩

theorem enclosing {n : ℕ} (a : Fin n → Window) :
    IsFrame (fun i => expand E (a i)) (boxSet (outer E)) := by
  have h : (-1:ℝ) < limit E := lt_trans (by norm_num) (limit_pos E)
  exact ⟨⟨outer E,⟨h,h⟩,rfl⟩,fun i => surrounds E (a i)⟩

theorem independent {n : ℕ} (a : Fin n → Window) (all : ∀ i, (a i).ends ⊆ E)
    (dis : ∀ i j x y, (a i).on x y → (a j).on x y → i = j) :
    (graph (fun i => expand E (a i))).IsIndepSet (↑(univ : Finset (Fin n))) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro i _ j _ ne adj
  exact adj.2 (separate E (all i) (all j) (fun x y h k => ne (dis i j x y h k)))

end
end SAP.Contact.Drawing.KB
