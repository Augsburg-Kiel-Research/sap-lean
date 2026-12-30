/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepFull

@[expose] public section

/-! Reading labels at arbitrary common slots gives the original meeting tests, including nonadjacent witnesses. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}

variable {q : ℕ → Frame ι} {s : ℕ} {v : FloorTag ι}

namespace Wired
variable (h : Wired T R M q L w)
include h


theorem have_tall (ha : L.TallAt T t A) : L.tallTag A (w A) ∈ (q t).tall := by
  obtain ⟨s,hs,d,hd,rfl⟩ := h.tall_used _ ha.1
  rw [(h.tall_here s hs d hd).2]
  exact h.pick_tall hs hd ha.2

omit h in
def name (L : Scene ι) (w : ι → ℕ) (j : ι) (f : Crossing ι) :=
  { f with tag := { f.tag with id := j, label := L.floor j, witness := w j } }

theorem rewrite_floor (ht : t < m) (hf : f ∈ (q t).floor) :
    name L w f.tag.id f = f := by
  obtain ⟨_,he,hw⟩ := h.floor_here _ ht f hf
  unfold name
  rw [←he,←hw]

theorem have_floor (hj : L.FloorAt T t j) : ∃ f, name L w j f ∈ (q t).floor := by
  obtain ⟨s,hs,f,hf,rfl⟩ := h.floor_used _ hj.1
  obtain ⟨z,hz,he⟩ := h.pick_floor hs hf hj.2
  have ht := hj.2.2.trans_lt (T.ends _)
  exact ⟨z,by rw [← he,h.rewrite_floor ht hz]; exact hz⟩

theorem tall_first (ha : A ∈ L.H) :
    (L.tallTag A (w A)).Valid T R M (q (T.first A)) :=
  (h.check ((T.length A).trans_lt (T.ends A))).tall _
    (h.have_tall ⟨ha,le_rfl,T.length A⟩)

theorem floor_first (hj : j ∈ L.F) : ∃ f, (name L w j f).Valid T R M (q (T.first j)) := by
  obtain ⟨f,hf⟩ := h.have_floor (j := j) (t := T.first j) ⟨hj,le_rfl,T.length _⟩
  exact ⟨_,(h.check ((T.length j).trans_lt (T.ends _))).floor _ hf⟩

theorem listed : L.Listed M := by
  refine ⟨h.type,h.tests,fun _ ha => (h.tall_first ha).shape,?_⟩
  intro j hj
  obtain ⟨f,hf⟩ := h.floor_first hj
  exact hf.shape

theorem floor_pair (hj : j ∈ L.F) :
    Here T j (w j) ∧ (q (w j)).slack = L.u j ∧
      ∃ A, L.Paired T (w j) A j ∧ r X A - X.height j = L.u j := by
  obtain ⟨f,hf⟩ := h.floor_first hj
  have hh : Here T j (w j) := hf.located
  have ht := hh.2.trans_lt (T.ends _)
  obtain ⟨z,hz⟩ := h.have_floor (j := j) ⟨hj,hh⟩
  obtain ⟨he,d,hd,hc,hs⟩ := ((h.check ht).floor _ hz).attained (h.date ht)
  have ha := (h.tall_here _ ht d hd).1
  refine ⟨hh,he,_,⟨ha,⟨hj,hh⟩,hh.meet ha.2,?_⟩,hs⟩
  rw [h.type]
  exact hc

theorem stacked (hj : j ∈ L.F) (hk : k ∈ L.F) (hn : j ≠ k) (hm : X.Meet j k) :
    (L.bottom j + X.height j ≤ L.bottom k ∨ L.bottom k + X.height k ≤ L.bottom j) ∧
    (L.query → X.height j ≤ X.height k → X.height j ≤ L.u k / 2^100) := by
  obtain ⟨t,hj',hk'⟩ := overlap T hm
  obtain ⟨f,hf⟩ := h.have_floor (j := j) ⟨hj,hj'⟩
  obtain ⟨z,hz⟩ := h.have_floor (j := k) ⟨hk,hk'⟩
  rw [h.tests]
  exact ((h.check t.isLt).stacked _ hf _ hz).2 hn (by rw [h.date t.isLt]; exact hj') (by rw [h.date t.isLt]; exact hk')

theorem separate (he : L.query) : L.Separate X :=
  fun _ hj _ hk hn hm => (h.stacked hj hk hn hm).2 he

theorem feasible : L.Feasible X R := by
  refine ⟨fun _ ha => (h.tall_first ha).place,?_,?_,?_,fun _ hj _ hk hn hm =>
    (h.stacked hj hk hn hm).1,?_⟩
  · intro A ha B hb hn hm
    obtain ⟨t,ha',hb'⟩ := overlap T hm
    exact hn (congrArg TallTag.id (card_le_one.mp (h.check t.isLt).single _
      (h.have_tall ⟨ha,ha'⟩) _ (h.have_tall ⟨hb,hb'⟩)))
  · intro j hj
    obtain ⟨_,_,A,hp,_⟩ := h.floor_pair hj
    refine ⟨?_,_,hp.1.1,hp.2.2.1⟩
    intro ha
    obtain ⟨s,hs,d,hd,rfl⟩ := h.tall_used _ ha
    obtain ⟨t,ht,f,hf,e⟩ := h.floor_used _ hj
    exact h.distinct hs hd ht hf e
  · intro j hj
    obtain ⟨f,hf⟩ := h.floor_first hj
    exact hf.place
  intro j hj A ha hm
  obtain ⟨t,hj',ha'⟩ := overlap T hm
  obtain ⟨f,hf⟩ := h.have_floor (j := j) ⟨hj,hj'⟩
  exact ((h.check t.isLt).fits _ (h.have_tall ⟨ha,ha'⟩) _ hf).split (by rw [h.date t.isLt]; exact hj')

end Wired

end Scene
end SAP.Quantitative.Saturation
