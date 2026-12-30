/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneAddress

@[expose] public section

/-! # Uniform polynomial bounds for scan elements, unions and restored frames -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


open Finset Turing.MultiTapeTM

def Budget (e : Ω → R) (p : Ω → ℕ → Prop) : Prop :=
  ∃ n : Ω → ℕ, Runs e n ∧ ∀ x b, n x ≤ b → p x b

variable {p q : Ω → ℕ → Prop} {a : Ω → A}

theorem Budget.and (h : Budget e p) (k : Budget e q) :
    Budget e (fun x b => p x b ∧ q x b) := by
  obtain ⟨n,hn,hp⟩ := h
  obtain ⟨m,hm,hq⟩ := k
  exact ⟨_,hn.plus hm,fun x b hb => ⟨hp _ _ ((Nat.le_add_right _ _).trans hb),
    hq _ _ ((Nat.le_add_left _ _).trans hb)⟩⟩

theorem Budget.imp (h : Budget e p) (he : ∀ x b, p x b → q x b) : Budget e q := by
  obtain ⟨n,hn,hp⟩ := h
  exact ⟨_,hn,fun x b hb => he x b (hp x b hb)⟩

theorem Runs.budget (h : Runs e a) : Budget e (fun x b => bits (a x) ≤ b) :=
  ⟨_,h.length,fun _ _ hb => hb⟩

theorem Runs.limit {n : Ω → ℕ} (h : Runs e n) : Budget e (fun x b => n x ≤ b) :=
  ⟨_,h,fun _ _ hb => hb⟩

theorem Scan.budgetAll {I : Ω → Type} {s : ∀ x, List (I x)} {a : ∀ x, I x → A}
    (h : Scan e s a) (p : ∀ x, I x → ℕ → Prop)
    (k : Budget (read s e a) (fun u b => p u.w u.item b)) :
    Budget e (fun x b => ∀ i ∈ s x, p x i b) := by
  obtain ⟨n,hn,hp⟩ := k
  classical
  let f := fun x i => if h : i ∈ s x then n ⟨x,i,h⟩ else 0
  have hc := h.map f (hn.congr fun u => by simp [f,u.mem])
  refine ⟨_,hc.length,fun x b hb i hi => hp ⟨x,i,hi⟩ _ ?_⟩
  have ht := bits_mem (List.mem_map_of_mem (f := f x) hi)
  rw [bits_nat,show f x i = n ⟨x,i,hi⟩ by simp [f,hi]] at ht
  exact ht.trans hb

theorem bits_pack {I : Type} [DecidableEq I] (a : I ↪ A) (s : Finset I) :
    bits (pack a s) = ∑ i ∈ s, (2*bits (a i)+1) := by
  change (encList code ((ordered a s).map a)).length = _
  rw [length_encList,List.map_map]
  have he := List.sum_toFinset (fun i => 2*bits (a i)+1) (ordered_nodup a s)
  rw [ordered_set] at he
  rw [he]
  rfl

theorem bits_union {I : Type} [DecidableEq I] (a : I ↪ A) (s t : Finset I) :
    bits (pack a (s ∪ t)) ≤ bits (pack a s) + bits (pack a t) := by
  rw [bits_pack,bits_pack,bits_pack]
  exact Nat.le.intro (Finset.sum_union_inter (f := fun i => 2*bits (a i)+1))

theorem Source.bits_restore (D : Source) (f : Scene.Frame D.Label)
    (t : Finset (Crossing D.Label)) :
    bits (D.view (f.restore t)) ≤ bits (D.view f) + bits (pack D.actor t) := by
  have hh := bits_union D.actor f.floor t
  simp only [Source.view,Function.Embedding.coeFn_mk,Scene.Frame.restore,bits_pair]
  omega

end SAP.Runtime
