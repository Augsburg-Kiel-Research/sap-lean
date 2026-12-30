/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeConfig

@[expose] public section

/-! The data needed for any network on the same board. -/
namespace SAP.Runtime
open Cells
variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {B : ∀ x, Board (D x).X (m x) (k x)}

structure HasBoard (e : Ω → R) (D : Ω → Source) {m k : Ω → ℕ}
    (B : ∀ x, Board (D x).X (m x) (k x)) : Prop where
  data : HasInput e D
  times : Runs e m
  columns : ∃ K : ℕ, ∀ x, k x = K
  ids : HasJobs e D (fun x => (B x).T.ids)
  first : HasTab e D (fun x => (B x).T.first)
  last : HasTab e D (fun x => (B x).T.last)
  lo : HasColumns e (fun x => (B x).lo)
  width : HasColumns e (fun x => (B x).width)

theorem HasBoard.base (h : HasBoard e D B) (p : Γ → Ω) {r : Γ → S}
    (q : Runs r (fun x => e (p x))) : HasBoard r (fun x => D (p x)) (fun x => B (p x)) := by
  obtain ⟨K,hK⟩ := h.columns
  exact ⟨h.data.base (p := p) q,h.times.base (p := p) q,⟨K,fun _ => hK _⟩,
    h.ids.base (p := p) q,h.first.base (p := p) q,h.last.base (p := p) q,
    h.lo.base (p := p) q,h.width.base (p := p) q⟩

theorem HasBoard.capture (h : HasBoard e D B) {I : Ω → Type} {l : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasBoard (read l e a) (fun u => D u.w) (fun u => B u.w) :=
  h.base Cursor.w (Runs.input _).fst

theorem HasBoard.cols (h : HasBoard e D B) : Runs e k := by
  obtain ⟨K,hK⟩ := h.columns
  exact (Runs.const K).congr fun x => (hK x).symm

theorem HasBoard.config (h : HasBoard e D B) (bounds : ∀ x, (B x).Bounds)
    (η : ℚ) (hp : 0 < η) (hu : η ≤ 1/32) :
    HasConfig e D (fun x => (B x).config (bounds x) η hp hu) := by
  refine ⟨h.data,h.times,h.columns,⟨η,hp,hu,fun _ => rfl⟩,.const 0,?_,
    h.ids,h.first,h.last,h.width,?_⟩
  · exact (((Runs.const 2).plus h.data.card).plus h.times).plus h.cols
  · intro Γ T _ p r q i c hi hc
    exact Runs.const true

end SAP.Runtime
