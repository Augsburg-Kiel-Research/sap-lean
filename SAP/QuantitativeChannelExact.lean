/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelOutput

@[expose] public section

/-!
# Exact upper endpoints and interval queries

A comparison chosen on every input slot observes every row label
throughout its lifetime. Consequently a negative test beyond the
far endpoint is justified on this path. All complete paths, including
those the algorithm constructs, have interval-valued positive tests.
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows Time
variable {ι σ W : Type}

def Regular (D : Survey σ W) (test : Test ι σ) (l r : ℚ) (a b : σ) :=
  ∀ x, D.Path l r a b x → ∀ i p q z,
    l ≤ p → p ≤ z → z ≤ q → q ≤ r →
    D.passes test a b x i p → D.passes test a b x i q → D.passes test a b x i z

def Exact (D : Survey σ W) (test : Test ι σ) (l r : ℚ) (a b : σ) (x : W)
    (s : Finset ι) (L R : ι → ℚ) :=
  ∀ i ∈ s, ∀ z, l ≤ z → z ≤ r → D.passes test a b x i z → L i ≤ z ∧ z ≤ R i

namespace Time

variable {X : Instance ι} {a : Answer ι} {l u r z : ℚ} {es fs : List (Tile ι)} {i : ι}

theorem observes.window (h : observes X a l r es)
    (hl : l ≤ X.start i) (hr : X.stop i ≤ r) (hz : 0 ≤ z) (hu : z ≤ X.capacity)
    (he : ∀ e ∈ es, meets X i e → openAt X z e) :
    lower X a i ≤ z ∧ z ≤ upper X a i := by
  have hf : Free X i z ⟨l,r,a⟩ := by
    intro j hj t hi ht h₁ h₂
    obtain ⟨e,hm,h₃,h₄,hj',hj''⟩ := h t h₁ h₂ _ hj ht
    have hh := free_edge (he _ hm) j hj' t hi ht h₃ h₄
    rw [hj''] at hh
    exact hh
  exact hf.point hl hr hz hu

end Time

theorem Zone.converse {X : Instance ι} {a : Answer ι} {p q z : ℚ} {d : Zone} {i : ι}
    (hl : 0 ≤ z) (hr : z ≤ extent X p q d)
    (h : lower X a i ≤ coord p q d z ∧ coord p q d z ≤ upper X a i) :
    base X a p q d i ≤ z ∧ z ≤ reach X a p q i d := by
  cases d <;> simp only [base,forward,extent,coord,origin,reach,Bool.false_eq_true,ite_true,
    ite_false,max_le_iff,le_sub_iff_add_le,le_min_iff] at h hr ⊢
  all_goals
    try rw [← le_sub_iff_add_le',max_le_iff]
  all_goals
    repeat' constructor
    all_goals linarith only [h.1,h.2,hl,hr]

namespace Scene
variable [LinearOrder ι] [Fintype ι] {X : Instance ι} {A : Scene ι} {all : Finset ι}
    {w : Route ι} {a : Answer ι} {s : Finset ι}

theorem Complete.tight (h : A.Complete X all w) (hc : A.Correct X)
    (ho : observes X a A.l.1 A.r.1 (line w)) :
    Exact (A.D X all) (A.test X all) 0 (A.left.extent X) (A.start X all) (A.finish X all)
      w s (Zone.base X a A.p A.q A.d) (fun i => Zone.reach X a A.p A.q i A.d) := by
  intro i _ z hl hr hz
  obtain ⟨hi,_,_,he⟩ := (h.point hc).mp hz
  obtain ⟨hb,hu⟩ := Channel.coord_range hc.left hl hr
  exact Zone.converse hl hr (ho.window (hc.first.trans hi.2.2.1)
    (hi.2.2.2.trans hc.last) hb hu he)

theorem Complete.convex (h : A.Complete X all w) (hc : A.Correct X)
    (i : ι) {p q z : ℚ} (hl : p ≤ z) (hr : z ≤ q)
    (hp : (A.D X all).passes (A.test X all) (A.start X all) (A.finish X all) w i p)
    (hq : (A.D X all).passes (A.test X all) (A.start X all) (A.finish X all) w i q) :
    (A.D X all).passes (A.test X all) (A.start X all) (A.finish X all) w i z := by
  obtain ⟨hi,hp,_,h₁⟩ := (h.point hc).mp hp
  obtain ⟨_,_,hq,h₂⟩ := (h.point hc).mp hq
  refine (h.point hc).mpr ⟨hi,hp.trans hl,hr.trans hq,?_⟩
  intro e he hm
  obtain ⟨ha,hb⟩ := h₁ _ he hm
  obtain ⟨hu,hv⟩ := h₂ _ he hm
  simp only [openAt,Channel.coord,Zone.coord] at ha hb hu hv ⊢
  split <;> rename_i hd
  · simp only [hd,ite_true] at ha hv
    constructor <;> linarith only [ha,hv,hl,hr]
  · simp [hd] at hu hb
    constructor <;> linarith only [hu,hb,hl,hr]

end Scene
end SAP.Quantitative.Trim
