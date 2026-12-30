/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneTimeline

@[expose] public section

/-! # Audit of adjacent frames and both boundary ports on a finite interval -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


open Finset
variable {q : ∀ x, ℕ → Scene.Frame (D x).Label}
    {P B : ∀ x, Scene.Fence (D x).Label} {v w : Ω → ℚ} {g : Ω → ℤ}
    {l u n : Ω → ℕ}


private theorem panel_iff {ι : Type} {X : Instance ι} [DecidableEq ι] {m : ℕ}
    (J : Scene.Job X m) (q : ℕ → Scene.Frame ι) (l u : ℕ)
    (P B : Fence ι) (v w : ℚ) (hl : l ≤ u) (hu : u < m) :
    Panel J.T J.R J.M q l u P B v w ↔
      (q l).src J.T = P ∧ (q u).dst J.T = B ∧
      (∀ t ∈ Icc l u, (q t).t = t ∧ (q t).Valid J.T J.R J.M ∧ w ≤ (q t).slack ∧
        ∀ f ∈ (q t).floor, v ≤ X.height f.tag.id) ∧
      ∀ t ∈ Ico l u, (q t).dst J.T = (q (t+1)).src J.T := by
  constructor
  · intro h
    refine ⟨h.start,h.stop,?_,?_⟩
    · intro t ht
      obtain ⟨a,b⟩ := mem_Icc.mp ht
      exact ⟨h.dated _ a b,h.checked _ a b,h.high _ a b,h.large _ a b⟩
    intro t ht
    exact h.link _ (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
  rintro ⟨hs,he,hv,hc⟩
  exact ⟨⟨fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).1,
    fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).2.1,fun _ h h' => hc _ (mem_Ico.mpr ⟨h,h'⟩)⟩,
    ⟨hl,hu⟩,hs,he,fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).2.2.1,
    fun _ h h' => (hv _ (mem_Icc.mpr ⟨h,h'⟩)).2.2.2⟩

theorem HasScene.panel (h : HasScene e D J) (hq : HasHistory e D m q)
    (hp : HasFence e D P) (hb : HasFence e D B) (hl : Runs e l) (hu : Runs e u)
    (hv : Runs e v) (hw : Runs e w) (hle : ∀ x, l x ≤ u x) (hlt : ∀ x, u x < m x) :
    Runs e (fun x => decide (Panel (J x).T (J x).R (J x).M (q x) (l x) (u x)
      (P x) (B x) (v x) (w x))) := by
  apply Runs.asDecision (fun x => panel_iff (J x) (q x) _ _ _ _ _ _ (hle x) (hlt x))
  have hs := h.src (hq.pick hl (fun x => (hle x).trans_lt (hlt x)))
  have he := h.dst (hq.pick hu hlt)
  refine Runs.conj (Runs.embEq (fun x => (D x).fence) hs hp) ?_
  refine Runs.conj (Runs.embEq (fun x => (D x).fence) he hb) ?_
  refine Runs.conj ?_ ?_
  · let c := setRead (fun x => Icc (l x) (u x)) e (fun _ => Function.Embedding.refl ℕ)
    have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
    have hh : HasHistory c (fun u => D u.w) (fun u => m u.w) (fun u => q u.w) := hq.capture
    have ht : Runs c (fun u => u.item) := HasSet.item
    have hf := hh.pick ht (fun t => (mem_Icc.mp ((mem_ordered _ _ _).mp t.mem)).2.trans_lt (hlt _))
    apply (hl.closed hu).forallMem
    refine Runs.conj (hf.t.equal ht) ?_
    refine Runs.conj (hc.valid hf) ?_
    refine Runs.conj (hw.capture.le hf.slack) ?_
    apply hf.floor.forallMem
    exact hv.capture.capture.le HasActor.item.tag.id.height
  let c := setRead (fun x => Ico (l x) (u x)) e (fun _ => Function.Embedding.refl ℕ)
  have hc : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hh : HasHistory c (fun u => D u.w) (fun u => m u.w) (fun u => q u.w) := hq.capture
  have ht : Runs c (fun u => u.item) := HasSet.item
  have hb' (t : Cursor (fun x => ordered (Function.Embedding.refl ℕ) (Ico (l x) (u x)))) :
      t.item+1 < m t.w :=
    Nat.lt_of_le_of_lt (mem_Ico.mp ((mem_ordered _ _ _).mp t.mem)).2 (hlt _)
  have hf := hh.pick ht (fun t => (Nat.lt_succ_self _).trans (hb' t))
  have hg := hh.pick (ht.plus (.const 1)) hb'
  apply (hl.halfOpen hu).forallMem
  exact Runs.embEq (e := c) (fun t => (D t.w).fence) (hc.dst hf) (hc.src hg)

end SAP.Runtime
