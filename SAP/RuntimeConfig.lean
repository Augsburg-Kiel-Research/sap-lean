/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeRecord
public import SAP.RuntimeGraph

@[expose] public section

/-! # Machine inputs for fixed and graph-dependent cell games -/
namespace SAP.Runtime
open Cells

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}

structure HasConfig (e : Ω → R) (D : Ω → Source) {m k : Ω → ℕ}
    (C : ∀ x, Fixed.Config (D x).X (m x) (k x)) : Prop where
  data : HasInput e D
  times : Runs e m
  columns : ∃ K : ℕ, ∀ x, k x = K
  accuracy : ∃ η : ℚ, 0 < η ∧ η ≤ 1/32 ∧ ∀ x, (C x).η = η
  price : Runs e (fun x => (C x).P)
  padded : Runs e (fun x => (C x).N)
  ids : HasJobs e D (fun x => (C x).T.ids)
  first : HasTab e D (fun x => (C x).T.first)
  last : HasTab e D (fun x => (C x).T.last)
  width : HasColumns e (fun x => (C x).width)
  permit : ∀ {Γ : Type 1} {S : Type} [Code S] (p : Γ → Ω) {r : Γ → S},
    Runs r (fun x => e (p x)) →
    ∀ {i : ∀ x, (D (p x)).Label} {c : ∀ x, Fin (k (p x))},
      HasJob r (fun x => D (p x)) i → Runs r (fun x => (c x).val) →
      Runs r (fun x => (C (p x)).permit (i x) (c x))

theorem HasConfig.base (h : HasConfig e D C) (p : Γ → Ω) {r : Γ → S}
    (k : Runs r (fun x => e (p x))) : HasConfig r (fun x => D (p x)) (fun x => C (p x)) := by
  obtain ⟨K,hK⟩ := h.columns
  obtain ⟨η,hp,hu,hη⟩ := h.accuracy
  refine ⟨h.data.base (p := p) k,h.times.base (p := p) k,⟨K,fun _ => hK _⟩,
    ⟨η,hp,hu,fun _ => hη _⟩,h.price.base (p := p) k,h.padded.base (p := p) k,
    h.ids.base (p := p) k,h.first.base (p := p) k,h.last.base (p := p) k,
    h.width.base (p := p) k,?_⟩
  intro Γ S _ q t hk i c hi hc
  exact h.permit (p ∘ q) (k.base (p := q) hk) (c := c) hi hc

theorem HasConfig.capture (h : HasConfig e D C) {I : Ω → Type} {l : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasConfig (read l e a) (fun u => D u.w) (fun u => C u.w) :=
  h.base Cursor.w (Runs.input _).fst

theorem HasConfig.cols (h : HasConfig e D C) : Runs e k := by
  obtain ⟨K,hK⟩ := h.columns
  exact (Runs.const K).congr fun x => (hK x).symm

theorem HasConfig.eta (h : HasConfig e D C) : Runs e (fun x => (C x).η) := by
  obtain ⟨η,_,_,hη⟩ := h.accuracy
  exact (Runs.const η).congr fun x => (hη x).symm

theorem HasConfig.delta (h : HasConfig e D C) : Runs e (fun x => Cells.delta (C x).η) := by
  obtain ⟨η,_,_,hη⟩ := h.accuracy
  exact (Runs.const (Cells.delta η)).congr fun x => by rw [hη]

theorem HasConfig.depth (h : HasConfig e D C) : Runs e (fun x => (C x).d) := by
  obtain ⟨η,_,_,hη⟩ := h.accuracy
  exact (h.padded.depth η).congr fun x => by simp [Fixed.Config.d,hη]

theorem HasConfig.leaves (h : HasConfig e D C) :
    Runs e (fun x => 2^(C x).d : Ω → ℕ) := by
  obtain ⟨η,hp,hu,hη⟩ := h.accuracy
  exact (h.padded.leaves hp (by linarith) (fun x => (C x).padded)).congr
    fun _ => by simp [Fixed.Config.d,hη]

theorem HasConfig.tokens (h : HasConfig e D C) : Runs e (fun x => (C x).n) := by
  obtain ⟨η,_,_,hη⟩ := h.accuracy
  exact (h.padded.tokens η).congr fun _ => by simp [Fixed.Config.n,hη]

theorem HasConfig.states (h : HasConfig e D C) :
    Scan e (fun x => RecordState.states (C x).n (m x) (k x))
      (fun x => Clocks.state (C x).n (m x) (k x)) := by
  obtain ⟨η,hp,hu,hη⟩ := h.accuracy
  obtain ⟨K,hK⟩ := h.columns
  apply h.tokens.states h.times _ K hK
  apply (h.padded.wordCount hp (by linarith) (fun x => (C x).padded)).mono
  intro x
  simp [Fixed.Config.n,hη]

theorem HasConfig.guess (h : HasConfig e D C) {i : ∀ x, (D x).Label} (hi : HasJob e D i) :
    HasConfig e D (fun x => (C x).guess (i x)) :=
  ⟨h.data,h.times,h.columns,h.accuracy,hi.profit,h.padded,h.ids,h.first,h.last,h.width,h.permit⟩

end SAP.Runtime
