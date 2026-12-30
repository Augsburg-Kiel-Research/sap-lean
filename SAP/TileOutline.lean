/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TileCover

@[expose] public section

/-! Intersect a closed cell from the inside with one from the outside.
A nonempty intersection lies on the boundary and has zero area. These
intersections cover the frontier even at a point where four cells meet. -/
namespace SAP.Contact.Drawing.Axes
open Finset
noncomputable section
open scoped Classical
variable {X Y : Finset ℝ} {P : Set Point} {b : Cell} {n : ℕ}

theorem describe (g : Grid X Y P b) (reg : closure (interior P) = P)
    (bound : P ⊆ b.core) (hx : X.card ≤ n) (hy : Y.card ≤ n) :
    Nonempty (Outline P (n^4) (n^8)) := by
  let bs := (cells X Y).filter (fun c => c.box ⊆ P)
  let ws := (edges X Y).filter (fun c => c.flat ∧ c.box ⊆ frontier P)
  have hc := size X Y hx hy
  have he : (edges X Y).card ≤ n^8 := by
    apply card_image_le.trans
    rw [card_product,show n^8 = n^4*n^4 by ring]
    exact Nat.mul_le_mul hc hc
  refine ⟨g.closed,bs.toList,ws.toList,?_,?_,?_,?_,?_⟩
  · rw [length_toList]
    exact (card_filter_le _ _).trans hc
  · rw [length_toList]
    exact (card_filter_le _ _).trans he
  · exact fun _ h => (mem_filter.mp (mem_toList.mp h)).2.1
  · intro z
    constructor
    · intro hz
      have hi : z ∈ closure (interior P) := by rwa [reg]
      obtain ⟨c,hm,hz,_,sub⟩ := g.reaches (.inl rfl) (bound hz) hi
      rw [reg] at sub
      exact ⟨c,mem_toList.mpr (mem_filter.mpr ⟨hm,sub⟩),hz⟩
    · rintro ⟨c,hc,hz⟩
      exact (mem_filter.mp (mem_toList.mp hc)).2 hz
  · intro z
    constructor
    · intro hz
      obtain ⟨c,hm,hz,hf,sub⟩ := g.rim (bound (g.closed.frontier_subset hz)) hz reg
      exact ⟨c,mem_toList.mpr (mem_filter.mpr ⟨hm,hf,sub⟩),hz⟩
    · rintro ⟨c,hc,hz⟩
      exact (mem_filter.mp (mem_toList.mp hc)).2.2 hz

theorem outline (closed : IsClosed P) (reg : closure (interior P) = P)
    (bound : P ⊆ b.core) (ax : avoids X Y P) (hx : X.card ≤ n) (hy : Y.card ≤ n) :
    Nonempty (Outline P ((n+2)^4) ((n+2)^8)) := by
  let A := insert b.l (insert b.r X)
  let B := insert b.d (insert b.u Y)
  have g : Grid A B P b := by
    refine ⟨closed,fun z hz => (ax z hz).imp ?_ ?_,by simp [A,B]⟩
    · exact fun h => mem_insert_of_mem (mem_insert_of_mem h)
    · exact fun h => mem_insert_of_mem (mem_insert_of_mem h)
  apply describe g reg bound
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ hx)))
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ hy)))

end
end SAP.Contact.Drawing.Axes
