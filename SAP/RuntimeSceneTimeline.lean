/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneReady

@[expose] public section

/-! # Accessing a saved frame history and restoring omitted actors -/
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


abbrev HasHistory (e : Ω → R) (D : Ω → Source) (m : Ω → ℕ)
    (q : ∀ x, ℕ → Scene.Frame (D x).Label) :=
  HasColumns e (fun x (i : Fin (m x)) => (D x).view (q x i.val))

theorem HasHistory.pick (h : HasHistory e D m q) (hn : Runs e n) (ht : ∀ x, n x < m x) :
    HasView e D (fun x => q x (n x)) :=
  HasColumns.apply h (i := fun x => ⟨n x,ht x⟩) hn

theorem Runs.upto (h : Runs e n) :
    HasSet e (fun _ => Function.Embedding.refl ℕ) (fun x => Finset.range (n x)) := by
  apply (Scan.toSet (a := fun _ => Function.Embedding.refl ℕ) h.range.records).congr
  intro x
  apply congrArg (pack (Function.Embedding.refl ℕ))
  ext
  simp

theorem Runs.closed (hl : Runs e l) (hu : Runs e u) :
    HasSet e (fun _ => Function.Embedding.refl ℕ) (fun x => Icc (l x) (u x)) := by
  apply ((hu.plus (.const 1)).upto.filter (fun x i => l x ≤ i)
    (hl.capture.leN HasSet.item)).congr
  intro x
  apply congrArg (pack (Function.Embedding.refl ℕ))
  ext
  simp [and_comm]

theorem Runs.halfOpen (hl : Runs e l) (hu : Runs e u) :
    HasSet e (fun _ => Function.Embedding.refl ℕ) (fun x => Ico (l x) (u x)) := by
  apply (hu.upto.filter (fun x i => l x ≤ i) (hl.capture.leN HasSet.item)).congr
  intro x
  apply congrArg (pack (Function.Embedding.refl ℕ))
  ext
  simp [and_comm]

theorem HasFence.carry (hp : HasFence e D P) (hb : HasFence e D B) (hv : Runs e v) :
    HasSet e (fun x => (D x).actor) (fun x => Scene.carry (D x).X (v x) (P x) (B x)) := by
  have t := (hp.floor.union hb.floor).filter (fun x z => (D x).X.height z.tag.id < v x)
    (HasLive.item.tag.id.height.lt hv.capture)
  apply t.image
  exact (Runs.item _ _ _).fst.pair ((Runs.item _ _ _).snd.pair (Runs.item _ _ _).snd)

theorem HasView.restore {f : ∀ x, Scene.Frame (D x).Label}
    (hf : HasView e D f) (hp : HasFence e D P) (hb : HasFence e D B) (hv : Runs e v) :
    HasView e D (fun x => (f x).restore (Scene.carry (D x).X (v x) (P x) (B x))) :=
  hf.t.pair (hf.previous.pair (hf.reading.pair (hf.following.pair
    (hf.slack.pair (hf.tall.pair (hf.floor.union (hp.carry hb hv)))))))

theorem HasHistory.restore (h : HasHistory e D m q) (hm : Runs e m)
    (hp : HasFence e D P) (hb : HasFence e D B) (hv : Runs e v) :
    HasHistory e D m (fun x t => (q x t).restore (Scene.carry (D x).X (v x) (P x) (B x))) := by
  let c := read (fun x => List.finRange (m x)) e (fun _ i => i.val)
  have hc : HasHistory c (fun u => D u.w) (fun u => m u.w) (fun u => q u.w) := h.capture
  apply hm.columns
  exact (hc.pick (Runs.item _ _ _) (fun u => u.item.isLt)).restore hp.capture hb.capture hv.capture

theorem HasScene.blank (h : HasScene e D J) (hp : HasFence e D P) (hb : HasFence e D B)
    (hl : Runs e l) (hu : Runs e u) (ht : Runs e n) :
    HasView e D (fun x => Scene.emptyFrame (J x) (l x) (u x) (P x) (B x) (n x)) := by
  have hn := Runs.const (e := e) (meterKey none)
  have h₁ := Runs.embIf (fun _ => meterKey) (hl.equal ht) hp.previous hn
  have h₂ := Runs.embIf (fun _ => meterKey) ((ht.plus (.const 1)).equal hu) hb.following hn
  have hz := HasSet.empty (a := fun x => (D x).mark) (e := e)
  exact ht.pair (h₁.pair (hn.pair (h₂.pair (h.radius.pair
    (hz.pair (hp.carry hb (h.radius.add (.const 1))))))))

theorem HasScene.blanks (h : HasScene e D J) (hp : HasFence e D P) (hb : HasFence e D B)
    (hl : Runs e l) (hu : Runs e u) :
    HasHistory e D m (fun x => Scene.emptyFrame (J x) (l x) (u x) (P x) (B x)) := by
  apply h.times.columns
  exact h.capture.blank hp.capture hb.capture hl.capture hu.capture (Runs.item _ _ _)

end SAP.Runtime
