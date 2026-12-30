/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeHistory

@[expose] public section

/-!
# Cutting before and after the first placement
-/
namespace SAP.Quantitative.Trim.History
open Finset
variable {ι σ W : Type} [LinearOrder ι] {H : History ι σ W} {p : Key ι σ}
    {w : Piece ι W}

theorem peel (g : H.Good p w) (hs : H.D.short w.route) (hn : w.jobs.tasks.Nonempty) :
    ∃ i v b c x y z, v ∈ H.grid ∧ H.ready p i v b c ∧
      x ∈ H.D.options p.atY (v-H.X.height i) p.mark b ∧
      y ∈ H.D.options (v-H.X.height i) v b c ∧
      H.Good (H.next p i v c) z ∧ H.D.short z.route ∧
      z.jobs.tasks.card < w.jobs.tasks.card ∧
      H.D.score H.X w ≤ H.D.pay x + H.D.pay y + H.X.profit i + H.D.score H.X z := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image w.jobs.tasks w.jobs.addr hn
  let u := w.jobs.addr i
  let v := u + H.X.height i
  have huv : u < v := lt_add_of_pos_right _ (H.X.pos i)
  have he : v - H.X.height i = u := add_sub_cancel_right _ _
  obtain ⟨hl,hr⟩ := g.pack.inside i hi
  obtain ⟨b,x,f,hx,h₁,hf,s₁,sf⟩ := H.D.split g.pack.path hs hl (huv.le.trans hr)
  obtain ⟨c,y,r,hy,h₂,h₃,s₂,s₃⟩ := H.D.split hf sf huv.le hr
  obtain ⟨x',hx',hp⟩ := H.D.realize h₁ s₁
  obtain ⟨y',hy',hq⟩ := H.D.realize h₂ s₂
  let z : Piece ι W := ⟨r,⟨w.jobs.tasks.erase i,w.jobs.addr⟩⟩
  have low (j : ι) (hj : j ∈ z.jobs.tasks) : v ≤ w.jobs.addr j := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact (g.pack.apart i hi j hj ne.symm).resolve_right (fun h =>
      (lt_add_of_pos_right _ (H.X.pos j)).not_ge (h.trans (hmin _ hj)))
  have read (z : ℚ) (hz : v ≤ z) :
      H.D.atHeight p.mark H.final w.route z = H.D.atHeight c H.final r z := by
    rw [hx,H.D.right h₁ hf (huv.le.trans hz),hy,H.D.right h₂ h₃ hz]
  refine ⟨i,v,b,c,x',y',z,g.listed _ hi,?_,by rw [he]; exact hx',by rw [he]; exact hy',
    ?_,s₃,card_erase_lt_of_mem hi,?_⟩
  · rw [ready,he]
    refine ⟨disjoint_right.mp g.fresh hi,hl,hr,g.close _ hi,?_,?_⟩
    · have h := g.pack.bottom i hi
      unfold Survey.passes at h
      rw [hx,H.D.left h₁ hf le_rfl,(H.D.last h₁).2] at h
      exact h
    · have h := g.pack.top i hi
      unfold Survey.passes at h
      rw [read v le_rfl,(H.D.first h₃).2] at h
      exact h
  · have sub : z.jobs.tasks ⊆ w.jobs.tasks := erase_subset _ _
    refine ⟨⟨h₃,fun j hj => ⟨low j hj,(g.pack.inside j (sub hj)).2⟩,?_,?_,
      fun j hj k hk => g.pack.apart j (sub hj) k (sub hk)⟩,?_,
      fun j hj => g.close j (sub hj),fun j hj => g.listed j (sub hj)⟩
    · intro j hj
      have h := g.pack.bottom _ (sub hj)
      unfold Survey.passes at h
      rw [read _ (low _ hj)] at h
      exact h
    · intro j hj
      have h := g.pack.top _ (sub hj)
      unfold Survey.passes at h
      rw [read _ ((low _ hj).trans (le_add_of_nonneg_right (H.X.pos j).le))] at h
      exact h
    · apply disjoint_left.mpr
      intro j hj hj'
      rcases mem_insert.mp (mem_filter.mp hj).1 with h|h
      · exact (mem_erase.mp hj').1 h
      · exact disjoint_left.mp g.fresh h (sub hj')
  · have hm : H.X.value w.jobs.tasks = H.X.profit i + H.X.value z.jobs.tasks :=
      (add_sum_erase _ H.X.profit hi).symm
    rw [Survey.score,hx,hy,H.D.add,H.D.add,hm,Survey.score]
    change _ ≤ _ + (H.D.pay r + _)
    linarith only [hp,hq]

end SAP.Quantitative.Trim.History
