/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelUnroll

@[expose] public section

/-!
# Frontier and profit identities for the selected time tile
-/
namespace SAP.Quantitative.Trim.Scene
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    {A : Scene ι} {X : Instance ι} {all : Finset ι} {w : Piece ι (Route ι)}

theorem Valid.output (h : A.Valid X all w) (hc : A.Correct X) :
    let t := A.output X w
    Sound X t ∧ (course X).src t = A.l ∧ (course X).dst t = A.r ∧
      Tile.pay X t = (A.D X all).score X w := by
  let b := build (line w.route)
  let a := b.a
  let u := A.unroll X w.jobs
  let t := A.output X w
  have hh : A.Complete X all w.route := h.path
  have ht := hh.realized hc
  have hl : b.l = A.l.1 := congrArg Prod.fst ht.first
  have hr : b.r = A.r.1 := congrArg Prod.fst ht.last
  have hu (i : ι) (hi : i ∈ u.tasks) : i ∈ all ∧ A.l.1 ≤ X.start i ∧ X.stop i ≤ A.r.1 := by
    have hm := (hh.window hc (h.bottom i hi)).1
    exact ⟨hm.1,hc.first.trans hm.2.2.1,hm.2.2.2.trans hc.last⟩
  have hd : Disjoint a.tasks u.tasks :=
    ht.disjoint.symm.mono_right (fun i hi => (hu i hi).1)
  have hv := (Rows.merge ht.sound.valid (h.windows hc) hd).1
  have he (z : ℚ) (hz : z = A.l.1 ∨ z = A.r.1) : front X t.a z = front X a z := by
    ext ⟨i,p⟩
    rw [mem_front,mem_front]
    constructor
    · rintro ⟨hi,h₁,h₂,hp⟩
      rcases mem_union.mp hi with hi|hi
      · exact ⟨hi,h₁,h₂,(ite_eq_left hi).symm.trans hp⟩
      · obtain ⟨_,h₃,h₄⟩ := hu _ hi
        rcases hz with rfl|rfl <;> linarith
    · rintro ⟨hi,h₁,h₂,hp⟩
      exact ⟨mem_union_left _ hi,h₁,h₂,(ite_eq_left hi).trans hp⟩
  refine ⟨⟨hc.range,hv,?_⟩,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨h₁,h₂⟩ := ht.sound.meet _ hi
      exact ⟨h₁.trans_eq hr,hl.symm.trans_lt h₂⟩
    · exact ⟨(X.valid i).trans_le (hu _ hi).2.2,(hu _ hi).2.1.trans_lt (X.valid i)⟩
  · refine Prod.ext rfl ?_
    exact (he _ (Or.inl rfl)).trans (by
      rw [← hl]; exact congrArg Prod.snd ht.first)
  · refine Prod.ext rfl ?_
    exact (he _ (Or.inr rfl)).trans (by
      rw [← hr]; exact congrArg Prod.snd ht.last)
  · have hs : Tile.tail X t.a.tasks t.l = Tile.tail X a.tasks b.l ∪ u.tasks := by
      ext i
      change i ∈ (a.tasks ∪ u.tasks).filter _ ↔ _
      simp only [mem_filter,mem_union,Tile.tail,hl]
      constructor
      · rintro ⟨hi|hi,hj⟩
        · exact Or.inl ⟨hi,hj⟩
        · exact Or.inr hi
      · rintro (⟨hi,hj⟩|hi)
        · exact ⟨Or.inl hi,hj⟩
        · exact ⟨Or.inr hi,(hu i hi).2.1⟩
    change X.value (Tile.tail X t.a.tasks t.l) = _
    rw [hs,Survey.score,Scene.pay,← ht.pay]
    exact sum_union (hd.mono_left (filter_subset _ _))

end SAP.Quantitative.Trim.Scene
