/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeScan

@[expose] public section

/-!
# Dynamic programming on reachable table rows

Each intermediate row is specified on prefixes of the driving list.
The transition receives only the encoded input, previous row and current
entry. A polynomial bound on reachable rows suffices. A size guard makes
the simulation polynomial on arbitrary records too, including records
that do not describe an instance.
-/
namespace SAP.Runtime
open Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I : Ω → Type} {e : Ω → R} {l : ∀ x, List (I x)} {a : ∀ x, I x → A}

structure Tick (l : ∀ x, List (I x)) where
  w : Ω
  seen : List (I w)
  item : I w
  before : seen ++ [item] <+: l w

def stepInput (l : ∀ x, List (I x)) (e : Ω → R) (a : ∀ x, I x → A)
    (s : ∀ x, List (I x) → B) (t : Tick l) :=
  ((e t.w,s t.w t.seen),a t.w t.item)

theorem Tick.pre (t : Tick l) : t.seen <+: l t.w :=
  (List.prefix_append _ _).trans t.before

theorem Tick.mem (t : Tick l) : t.item ∈ l t.w :=
  t.before.subset (List.mem_append.mpr (Or.inr List.mem_cons_self))

section
variable (c d : ℕ) (init : R → B) (next : (R × B) × A → B)

private def budget (r : R) := c * (bits r + 1) ^ d + bits (init r)

private theorem budget_time (h : ComputableInPolyTime init code code) :
    ComputableInPolyTime (budget c d init) code code :=
  Runs.realize (((Runs.const c).times
    ((((Runs.input id).length).plus (.const 1)).powN d)).plus
    ((Runs.input id).call h).length)

private def guard (r : R) (s : B) (i : A) :=
  let v := next ((r,s),i)
  if bits v ≤ budget c d init r then v else init r

private theorem guard_time (h : ComputableInPolyTime init code code)
    (k : ComputableInPolyTime next code code) :
    ComputableInPolyTime (fun p : (R × B) × A => guard c d init next p.1.1 p.1.2 p.2)
      code code := by
  let v := Runs.input (fun p : (R × B) × A => p)
  have f := v.call k
  have b := v.fst.fst.call (budget_time c d init h)
  exact ((f.length.leN b).branch f (v.fst.fst.call h)).realize

private theorem table_time {L : R → List A} (hl : ComputableInPolyTime L code code)
    (h : ComputableInPolyTime init code code) (k : ComputableInPolyTime next code code) :
    ComputableInPolyTime (fun r => (L r).foldl (guard c d init next r) (init r)) code code := by
  have hb : ComputableInPolyTime (budget c d init) code encUnary := budget_time c d init h
  refine ComputableInPolyTime.foldlWith_inv (encA := code) (encL := encList code)
    (step := guard c d init next) .id' hl h (guard_time c d init next h k)
    (fun r s => bits s ≤ budget c d init r) (fun _ => Nat.le_add_left _ _)
    ?_ hb.polyBounded (fun _ _ h => h)
  intro r s i _ _
  unfold guard
  dsimp only
  split
  · assumption
  · exact Nat.le_add_left _ _

end

theorem Scan.fold (h : Scan e l a) (s : ∀ x, List (I x) → B)
    (init : Runs e (fun x => s x []))
    (next : Runs (stepInput l e a s) (fun t => s t.w (t.seen ++ [t.item])))
    {b : Ω → ℕ} (size : Bound e b)
    (cost : ∀ x u, u <+: l x → bits (s x u) ≤ b x) :
    Runs e (fun x => s x (l x)) := by
  obtain ⟨L,hL,hls⟩ := h
  obtain ⟨v,hv,hvs⟩ := init
  obtain ⟨F,hF,hfs⟩ := next
  obtain ⟨c,d,hd⟩ := size.exists_le
  refine ⟨_,table_time c d v F hL hv hF,fun x => ?_⟩
  suffices hs : ∀ u, u <+: l x →
      (u.map (a x)).foldl (guard c d v F (e x)) (v (e x)) = s x u by
    rw [hls]
    exact hs (l x) (by simp)
  intro u
  induction u using List.reverseRecOn with
  | nil => exact fun _ => hvs x
  | append_singleton u i ih =>
    intro hu
    have hg : F ((e x,s x u),a x i) = s x (u ++ [i]) := hfs ⟨x,u,i,hu⟩
    have hb : bits (s x (u ++ [i])) ≤ budget c d v (e x) :=
      (cost x _ hu).trans ((hd x).trans (Nat.le_add_right _ _))
    rw [List.map_append,List.foldl_append,ih ((List.prefix_append _ _).trans hu)]
    simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,guard,hg,ite_eq_left hb]

end SAP.Runtime
