/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneParcel

@[expose] public section

/-! # Retrieval of the greatest stored reply at each port -/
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

variable {i : ∀ x, (D x).Label}

def maxima (l : List ℕ) := (l.filter fun t => decide (∀ j ∈ l, j ≤ t)).take 1

private theorem maxima_spec {I : Type} (s : Finset I) (f : I → WithBot ℕ)
    (l : List ℕ) (hl : ∀ j, j ∈ l ↔ ∃ i ∈ s, f i = WithBot.some j) :
    maxima l = tagKey (s.sup (α := WithBot ℕ) f) := by
  let t := s.sup f
  let k := l.filter fun n => decide (∀ j ∈ l, j ≤ n)
  have he (j : ℕ) : j ∈ k ↔ t = WithBot.some j := by
    rw [show k = _ from rfl, List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨hj,hmax⟩
      obtain ⟨i,hi,hu⟩ := (hl j).mp hj
      refine le_antisymm (Finset.sup_le fun p hp => ?_) (hu ▸ le_sup hi)
      cases eq_or_ne (f p) ⊥ with
      | inl h => rw [h]; exact bot_le
      | inr h =>
        obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h
        rw [← ha]
        exact WithBot.coe_le_coe.mpr (hmax _ ((hl _).mpr ⟨_,hp,ha.symm⟩))
    intro h
    constructor
    · have hne : s.Nonempty := by
        by_contra hn
        unfold t at h
        rw [Finset.not_nonempty_iff_eq_empty.mp hn,sup_empty] at h
        exact WithBot.bot_ne_coe h
      obtain ⟨i,hi,hf⟩ := exists_mem_eq_sup s hne f
      exact (hl _).mpr ⟨i,hi,hf.symm.trans h⟩
    intro n hn
    obtain ⟨i,hi,hu⟩ := (hl _).mp hn
    apply WithBot.coe_le_coe.mp
    rw [←hu,←h]
    exact le_sup hi
  change k.take 1 = tagKey t
  cases h : t with
  | bot =>
    have hnil : k = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj =>
      WithBot.bot_ne_coe (h.symm.trans ((he j).mp hj))
    rw [hnil]; rfl
  | coe i =>
    have hi := (he i).mpr h
    cases hk : k with
    | nil => rw [hk] at hi; contradiction
    | cons j a =>
      have hj := (he j).mp (by rw [hk]; exact List.mem_cons_self)
      have e : i = j := WithBot.coe_eq_coe.mp (h.symm.trans hj)
      rw [e]; rfl

theorem Runs.maxima {l : Ω → List ℕ} (h : Runs e l) :
    Runs e (fun x => Runtime.maxima (l x)) := by
  apply Runs.take _ (.const 1)
  apply h.keep
  apply Scan.forallMem (Runs.records h.capture)
  exact Runs.slot.leN Runs.slot.capture

theorem HasSet.supTag {I : Ω → Type} {a : ∀ x, I x ↪ A} {s : ∀ x, Finset (I x)}
    (h : HasSet e a s) (f : ∀ x, I x → Option ℕ)
    (k : Runs (setRead s e a) (fun u => tagKey (f u.w u.item))) :
    Runs e (fun x => tagKey ((s x).sup (α := WithBot ℕ) (fun i => f x i))) := by
  apply (h.scan.flatMap (fun x i => tagKey (f x i)) k).maxima.congr
  intro x
  apply maxima_spec (s x) (fun i => f x i)
  intro j
  simp [tagKey,singletonKey,WithBot.some]
  rfl

theorem HasFence.tags (h : HasFence e D P) :
    HasSet e (fun x => (D x).body) (fun x => (P x).tags) := by
  apply h.floor.image
  exact HasLive.item.tag

theorem HasFence.retrieve (h : HasFence e D P) (hi : HasJob e D i) :
    Runs e (fun x => replyKey ((P x).retrieve (i x))) := by
  have t := h.floor.filter (fun x f => f.tag.id = i x) (HasLive.item.tag.id.eq hi.capture)
  exact (t.supTag (fun _ f => f.state.left) (Runs.item _ _ _).snd.fst).pair
    (t.supTag (fun _ f => f.state.right) (Runs.item _ _ _).snd.snd)

end SAP.Runtime
