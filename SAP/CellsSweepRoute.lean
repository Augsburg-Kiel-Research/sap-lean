/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepAdmission
public import SAP.CellsArrivalChains

@[expose] public section

/-! On a route of the local graph, the rational entry records and offers jointly implement precisely the lifetime predicate. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι σ E ν : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {a l u : ℕ} {g : ℤ} {ts : List (Fin m)}
    {P : SlotGraph ι σ E m (Palette.palette R a g).card 0}
    {B : Arrival ι E ν (Palette.palette R a g).card}
    {es : List E} {i : ι} {c : Fin (Palette.palette R a g).card}

structure Trace [DecidableEq ι] (T : Schedule X m) (L : Scene ι) (R : ℚ) (a : ℕ) (g : ℤ)
    (P : SlotGraph ι σ E m (Palette.palette R a g).card 0)
    (B : Arrival ι E ν (Palette.palette R a g).card)
    (ts : List (Fin m)) (es : List E) : Prop where
  dates : es.map P.time = ts
  geometry : L.Physical X R
  separation : L.query → L.Separate X
  tests : ∃ (l u : ℕ) (W : Survey ι),
    (∀ i, Window.Inside T ts i → inside T l u i) ∧
    L.High T R l u (level a g) ∧ W.Sound T L R l u a g ∧
    (∀ i c, P.allow i c = static T L.query W l u i) ∧
    ∀ e ∈ es, ∃ s : Entry ι, s.Sound T L R u a g (P.time e).val ∧
      ∀ i c, B.allow i (B.observe e) c = s.allow T L.query i
  offers : ∀ e ∈ es, ∀ c, P.offer e c ↔ L.Offer T a g (P.time e).val (Palette.index R a g c).val

variable [DecidableEq ι]

theorem Trace.covers (h : L.Trace T R a g P B ts es) (hi : Window.Inside T ts i)
    {t : Fin m} (ht : Here T i t.val) : ∃ e ∈ es, P.time e = t :=
  List.mem_map.mp (h.dates.symm ▸ hi t ht)

theorem Trace.clear (h : L.Trace T R a g P B ts es) (hi : Window.Inside T ts i) :
    (∀ e ∈ es, Here T i (P.time e).val → P.offer e c) ↔
      L.Free X i (Palette.index R a g c).val := by
  rw [h.geometry.free T (Palette.index R a g c).property]
  constructor
  · intro hm t ht
    obtain ⟨e,he,rfl⟩ := h.covers hi ht
    exact (h.offers e he c).mp (hm e he ht)
  intro hm e he ht
  exact (h.offers e he c).mpr (hm _ ht)

theorem Trace.permission (h : L.Trace T R a g P B ts es)
    (hr : 0 ≤ R) (hc : 2*R < X.capacity) (hi : Window.Inside T ts i)
    (ht : X.height i ≤ (Palette.board T R a g).width c) :
    B.permits T P i c es ↔ L.Permit X a g i (Palette.index R a g c).val := by
  obtain ⟨hu,hh⟩ := palette_height (Palette.index R a g c).property ht
  obtain ⟨l,u,W,h₁,h₂,h₃,h₄,h₅⟩ := h.tests
  have he (e : E) (he : e ∈ es) (hm : (P.time e).val = T.first i) :
      (i ∉ L.H ∧ i ∉ L.F ∧ L.Group X a g i) ↔ P.allow i c ∧ B.allow i (B.observe e) c := by
    obtain ⟨s,hs,hh'⟩ := h₅ _ he
    rw [hm] at hs
    rw [h₄,hh']
    exact hs.admit h₃ h.geometry h.separation hr hc h₂ (h₁ _ hi) hu hh
  have ex : ∃ e ∈ es, (P.time e).val = T.first i := by
    let t : Fin m := ⟨T.first i,(T.length i).trans_lt (T.ends _)⟩
    obtain ⟨e,he,ht'⟩ := h.covers hi (t := t) ⟨le_rfl,T.length i⟩
    exact ⟨e,he,congrArg Fin.val ht'⟩
  obtain ⟨e,he',hh'⟩ := ex
  rw [Arrival.permits,h.clear hi]
  constructor
  · rintro ⟨hp,hq,hf⟩
    obtain ⟨hn,hm,hg⟩ := (he _ he' hh').mpr ⟨hp,hq _ he' hh'⟩
    exact ⟨hn,hm,hg,hf⟩
  rintro ⟨hn,hm,hg,hf⟩
  have h₀ := And.intro hn (And.intro hm hg)
  exact ⟨((he _ he' hh').mp h₀).1,fun e he' h' => ((he e he' h').mp h₀).2,hf⟩

end Scene
end SAP.Quantitative.Saturation
