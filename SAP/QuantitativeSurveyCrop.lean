/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelExact

@[expose] public section

/-!
# Optimizing the two unused ends of a height path
-/
namespace SAP.Quantitative.Trim.Survey
variable {ι σ W : Type}
    (D : Survey σ W) (l u r : ℚ) (a d : σ) (f : σ → σ → List (Piece ι W))

def wrap (x : W) (w : Piece ι W) (z : W) : Piece ι W :=
  ⟨D.join x (D.join w.route z),w.jobs⟩

def surround := D.states.flatMap fun b => D.states.flatMap fun c =>
  (D.options l 0 a b).flatMap fun x => (D.options u r c d).flatMap fun z =>
  (f b c).map fun w => D.wrap x w z

variable {D l u r a d f} {X : Instance ι} {test : Test ι σ} {w : W} {P : ℚ}

theorem surround_bound (h : D.Path l r a d w) (hs : D.short w)
    (hl : l ≤ 0) (hu : 0 ≤ u) (hr : u ≤ r)
    (hg : ∀ b c x, D.Path 0 u b c x → D.short x →
      (∃ p, D.Path l 0 a b p) → (∃ q, D.Path u r c d q) →
      (∀ z, 0 ≤ z → z ≤ u → D.atHeight a d w z = D.atHeight b c x z) →
      ∃ y ∈ f b c, D.Pack X test 0 u b c y ∧ D.pay x + P ≤ D.score X y) :
    ∃ y ∈ D.surround l u r a d f, D.Pack X test l r a d y ∧ D.pay w + P ≤ D.score X y := by
  obtain ⟨b,x,q,he,hx,hq,sx,sq⟩ := D.split h hs hl (hu.trans hr)
  obtain ⟨c,y,z,hf,hy,hz,sy,sz⟩ := D.split hq sq hu hr
  obtain ⟨v,hv,hv',hp⟩ := hg b c y hy sy ⟨_,hx⟩ ⟨_,hz⟩ (by
    intro i hi hj
    rw [he,D.right hx hq hi,hf,D.left hy hz hj])
  obtain ⟨x',hm,h₁⟩ := D.realize hx sx
  obtain ⟨z',hn,h₂⟩ := D.realize hz sz
  have ha := D.valid hm
  have hb := D.valid hn
  refine ⟨D.wrap x' v z',List.mem_flatMap.mpr ⟨b,(D.first hy).1,List.mem_flatMap.mpr
    ⟨c,(D.last hy).1,List.mem_flatMap.mpr ⟨_,hm,List.mem_flatMap.mpr
      ⟨_,hn,List.mem_map.mpr ⟨_,hv,rfl⟩⟩⟩⟩⟩,?_,?_⟩
  · have hh (z : ℚ) (hz : 0 ≤ z) (hj : z ≤ u) :
        D.atHeight a d (D.wrap x' v z').route z = D.atHeight b c v.route z := by
      rw [wrap,D.right ha (D.glue hv'.path hb) hz,D.left hv'.path hb hj]
    refine ⟨D.glue ha (D.glue hv'.path hb),fun i hi =>
      ⟨hl.trans (hv'.inside i hi).1,(hv'.inside i hi).2.trans hr⟩,?_,?_,hv'.apart⟩
    · intro i hi
      have hw := (le_add_of_nonneg_right (a := v.jobs.addr i) (X.pos i).le).trans (hv'.inside i hi).2
      change D.passes test a d (D.wrap x' v z').route i (v.jobs.addr i)
      rw [passes,hh _ (hv'.inside i hi).1 hw]
      exact hv'.bottom _ hi
    · intro i hi
      have hw := (hv'.inside i hi).1.trans (le_add_of_nonneg_right (X.pos i).le)
      change D.passes test a d (D.wrap x' v z').route i (v.jobs.addr i + X.height i)
      rw [passes,hh _ hw (hv'.inside i hi).2]
      exact hv'.top _ hi
  · simp only [he,hf,score,wrap,D.add] at hp ⊢
    linarith only [h₁,h₂,hp]

end SAP.Quantitative.Trim.Survey
