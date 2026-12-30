/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelPair

@[expose] public section

/-!
# Exact point queries on a complete height path
-/
namespace SAP.Quantitative.Trim.Scene
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    {A : Scene ι} {X : Instance ι} {all : Finset ι} {w : Route ι} {i : ι} {z : ℚ}

theorem Complete.point (h : A.Complete X all w) (hc : A.Correct X) :
    (A.D X all).passes (A.test X all) (A.start X all) (A.finish X all) w i z ↔
      A.relevant X all i ∧ 0 ≤ z ∧ z ≤ A.left.extent X ∧
        ∀ e ∈ line w, meets X i e → openAt X (A.left.coord z) e := by
  have hs₁ (e : Tile ι) (he : e ∈ w.1) :=
    (mem_edges (List.mem_filter.mp (h.edges.1 _ he)).1).1
  have hs₂ (e : Tile ι) (he : e ∈ w.2) :=
    (mem_edges (List.mem_filter.mp (h.edges.2 _ he)).1).1
  rw [Survey.passes,test,decide_eq_true_eq]
  refine and_congr_right fun hi => and_congr_right fun hl => and_congr_right fun hr => ?_
  have h₁ := hit_left h.traces.1 hs₁ (hc.time.trans_lt hi.2.1.2)
  have he := (congrArg Prod.fst hc.cut).symm.trans hc.time
  have h₂ := hit_right h.traces.2 hs₂ (hi.2.1.1.trans_eq he.symm)
  have hl' (e : Tile ι) (he : e ∈ w.1) (hm : meets X i e) : meets X A.j e := by
    have hh : (course X).Journey A.l ((course X).back.start A.l A.e) w.1.reverse :=
      h.traces.1.reverse
    have ht := (ordered hh (fun e he => hs₁ _ (List.mem_reverse.mp he))).1
      e (List.mem_reverse.mpr he)
    exact ⟨hi.2.2.1.trans_lt hm.1,
      (hs₁ _ he).lt.trans_le (ht.2.trans (hc.time.le.trans hc.j.2.le))⟩
  have hr' (e : Tile ι) (he' : e ∈ w.2) (hm : meets X i e) : meets X A.k e := by
    have ht := (ordered h.traces.2 hs₂).1 e he'
    exact ⟨(hc.k.1.trans (he.ge.trans ht.1)).trans_lt (hs₂ _ he').lt,
      hm.2.trans_le hi.2.2.2⟩
  have ha := Channel.passes (M := (course X).back) (b := A.l) (e := A.e)
    hc.left hl hr h.edges.1 hl' h₁
  have hb := Channel.passes (M := course X) (b := A.r) (e := A.f)
    hc.right hl hr h.edges.2 hr' h₂
  apply (and_congr ha hb).trans
  constructor
  · rintro ⟨h₁,h₂⟩ e he
    rcases List.mem_append.mp he with he|he
    · exact h₁ _ (List.mem_reverse.mp he)
    · exact h₂ _ he
  · intro hm
    exact ⟨fun e he => hm _ (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr he))),
      fun e he => hm _ (List.mem_append.mpr (Or.inr he))⟩

theorem Complete.window (h : A.Complete X all w) (hc : A.Correct X)
    (hp : (A.D X all).passes (A.test X all) (A.start X all) (A.finish X all) w i z) :
    let a := (build (line w)).a
    A.relevant X all i ∧ lower X a i ≤ A.left.coord z ∧ A.left.coord z ≤ upper X a i := by
  obtain ⟨hi,hl,hr,he⟩ := (h.point hc).mp hp
  have ht := h.realized hc
  obtain ⟨hb,hu⟩ := Channel.coord_range hc.left hl hr
  have h₁ : (build (line w)).l = A.l.1 := congrArg Prod.fst ht.first
  have h₂ : (build (line w)).r = A.r.1 := congrArg Prod.fst ht.last
  exact ⟨hi,(ht.free _ _ he).point
    (h₁.le.trans (hc.first.trans hi.2.2.1)) ((hi.2.2.2.trans hc.last).trans h₂.ge) hb hu⟩

end SAP.Quantitative.Trim.Scene
