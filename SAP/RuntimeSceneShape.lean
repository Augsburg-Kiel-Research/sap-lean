/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneBudget
public import SAP.RuntimeSceneDepth

@[expose] public section

/-! # Credit as sums of input profits and additive size bounds along any chosen tour -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


namespace Source
variable (D : Source)

/-- Credits can include repeated jobs. The bound counts input-size blocks of payments. -/
def Paid (k : ℕ) (v : ℚ) :=
  ∃ l : List D.Label, l.length ≤ k*D.ids.length ∧ (l.map D.X.profit).sum = v

structure Keeps (m b f k : ℕ) (F : Parcel D.Label) : Prop where
  trace : ∀ t < m, bits (D.view (F.frame t)) ≤ f
  output : ∀ i, bits (F.answer.addr i) ≤ b
  paid : D.Paid k F.credit

variable {D} {k k' m b f : ℕ} {u v : ℚ} {F G : Parcel D.Label}

theorem Paid.mono (h : D.Paid k v) (h' : k ≤ k') : D.Paid k' v := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨l,hl.trans (Nat.mul_le_mul_right _ h'),he⟩

theorem Paid.plus (h : D.Paid k u) (g : D.Paid k' v) : D.Paid (k+k') (u+v) := by
  obtain ⟨l,hl,he⟩ := h
  obtain ⟨r,hr,hf⟩ := g
  exact ⟨l++r,by rw [List.length_append,add_mul]; exact Nat.add_le_add hl hr,by simp [he,hf]⟩

theorem paidValue (D : Source) (s : Finset D.Label) : D.Paid 1 (D.X.value s) := by
  refine ⟨s.toList,?_,?_⟩
  · rw [one_mul]
    exact s.nodup_toList.length_le_of_subset (fun i _ => D.all i)
  · have hh := List.sum_toFinset D.X.profit s.nodup_toList
    rw [Finset.toList_toFinset] at hh
    exact hh.symm

theorem Keeps.join (h : D.Keeps m b f k F) (g : D.Keeps m b f k' G) (t : ℕ) :
    D.Keeps m b f (k+k') (F.join t G) where
  trace s hs := by
    change bits (D.view (if s < t then F.frame s else G.frame s)) ≤ f
    split
    · exact h.trace s hs
    exact g.trace s hs
  output i := by
    change bits (if i ∈ F.answer.tasks then F.answer.addr i else G.answer.addr i) ≤ b
    split
    · exact h.output i
    exact g.output i
  paid := h.paid.plus g.paid

theorem Keeps.add (h : D.Keeps m b f k F) {a : Answer D.Label} (ha : ∀ i, bits (a.addr i) ≤ b) :
    D.Keeps m b f (k+1) (F.add D.X a) where
  trace := h.trace
  output i := by
    change bits (if i ∈ F.answer.tasks then F.answer.addr i else a.addr i) ≤ b
    split
    · exact h.output i
    exact ha i
  paid := h.paid.plus (D.paidValue _)

theorem Keeps.mono (h : D.Keeps m b f k F) (h' : k ≤ k') : D.Keeps m b f k' F :=
  ⟨h.trace,h.output,h.paid.mono h'⟩

variable {p q : Scene.Vertex D.Label} {E es : List (Scene.Step D.Label m)}

theorem keepTour (h : Tour E p q es)
    (hz : D.Keeps m b f 0 (Parcel.empty D.Label))
    (ht : ∀ e ∈ E, startTime e.src < startTime e.dst ∧
      D.Keeps m b f (k * (startTime e.dst - startTime e.src)) e.saved) :
    startTime p ≤ startTime q ∧
    D.Keeps m b f (k * (startTime q - startTime p)) (bundle es) := by
  induction h with
  | nil p => exact ⟨le_rfl,hz.mono (Nat.zero_le _)⟩
  | @cons e q es he _ ih =>
    obtain ⟨hs,hk⟩ := ht e he
    refine ⟨hs.le.trans ih.1,(hk.join ih.2 (startTime e.dst)).mono ?_⟩
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := ih.1
    omega

end Source
end SAP.Runtime
