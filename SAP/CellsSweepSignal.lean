/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepNearest

@[expose] public section

/-! At a cut some witnesses may already be past and others still to come. Each side needs one slot number or a sentinel. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

namespace Signal
variable {p : ℕ → Prop} {m t s l u : ℕ} {a b : Option ℕ}

def Before (p : ℕ → Prop) (t : ℕ) (a : Option ℕ) :=
  (∀ i ∈ a, i < t ∧ p i) ∧ (∀ i, i < t → p i → ∃ j ∈ a, i ≤ j)

def After (p : ℕ → Prop) (m t : ℕ) (a : Option ℕ) :=
  (∀ i ∈ a, t ≤ i ∧ i < m ∧ p i) ∧ (∀ i, t ≤ i → i < m → p i → ∃ j ∈ a, j ≤ i)

def slide (p : ℕ → Prop) [DecidablePred p] (t : ℕ) (a : Option ℕ) :=
  if p t then some t else a

theorem Before.unique (ha : Before p t a) (hb : Before p t b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      obtain ⟨hl,hh⟩ := hb.1 j rfl
      obtain ⟨i,hi,_⟩ := ha.2 j hl hh
      contradiction
  | some i =>
    obtain ⟨hl,hh⟩ := ha.1 i rfl
    obtain ⟨j,hj,hij⟩ := hb.2 i hl hh
    obtain ⟨hu,hp⟩ := hb.1 j hj
    obtain ⟨k,hk,hjk⟩ := ha.2 j hu hp
    obtain rfl := Option.mem_some_iff.mp hk
    have := le_antisymm hij hjk
    subst j
    exact hj.symm

theorem After.unique (ha : After p m t a) (hb : After p m t b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      obtain ⟨hl,hu,hh⟩ := hb.1 j rfl
      obtain ⟨i,hi,_⟩ := ha.2 j hl hu hh
      contradiction
  | some i =>
    obtain ⟨hl,hu,hh⟩ := ha.1 i rfl
    obtain ⟨j,hj,hji⟩ := hb.2 i hl hu hh
    obtain ⟨hl',hu',hp⟩ := hb.1 j hj
    obtain ⟨k,hk,hkj⟩ := ha.2 j hl' hu' hp
    obtain rfl := Option.mem_some_iff.mp hk
    have := le_antisymm hkj hji
    subst j
    exact hj.symm

theorem Before.step [DecidablePred p] (h : Before p t a) :
    Before p (t+1) (slide p t a) := by
  unfold slide
  split
  next hp =>
    exact ⟨fun i hi => by obtain rfl := Option.mem_some_iff.mp hi; exact ⟨Nat.lt_succ_self _,hp⟩,
      fun _ hi _ => ⟨t,rfl,Nat.lt_succ_iff.mp hi⟩⟩
  next hp =>
    refine ⟨fun i hi => ⟨(h.1 _ hi).1.trans (Nat.lt_succ_self _),(h.1 _ hi).2⟩,?_⟩
    intro i hi he
    exact h.2 _ (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun e => hp (e ▸ he))) he

theorem After.step [DecidablePred p] (ht : t < m) (h : After p m (t+1) a) :
    After p m t (slide p t a) := by
  unfold slide
  split
  next hp =>
    exact ⟨fun i hi => by obtain rfl := Option.mem_some_iff.mp hi; exact ⟨le_rfl,ht,hp⟩,
      fun _ hi _ _ => ⟨t,rfl,hi⟩⟩
  next hp =>
    refine ⟨fun i hi => ⟨(Nat.le_succ _).trans (h.1 _ hi).1,(h.1 _ hi).2⟩,?_⟩
    intro i hi hu he
    exact h.2 _ (lt_of_le_of_ne hi (fun e => hp (e.symm ▸ he))) hu he

end Signal

end Scene
end SAP.Quantitative.Saturation
