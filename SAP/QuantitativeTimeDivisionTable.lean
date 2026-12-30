/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeDivisionBranches
public import SAP.QuantitativeTimeDivisionArea

@[expose] public section

/-! The whole recursive dissection on polynomially bounded rows. -/
namespace SAP.Runtime
open Finset

open Quantitative Dissection
namespace Split
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {P : Ω → Division A}
    {s t : ∀ x, Region (P x).I} {r : ∀ x, Rule (P x).I}
    {l : ∀ x, List (Region (P x).I)} {row : ∀ x, Dissection.Row (P x).I}
    {i j : ∀ x, (P x).I}
variable [DecidableEq A]
open Turing.MultiTapeTM

omit [DecidableEq A] in
theorem Division.row_size (T : Division A) (s : Finset T.I) (n : ℕ) :
    bits ((table T.w (T.sep.regions s) T.sep.branches n).map T.line) ≤
      dissectionSize (T.sep.regions s).length (bits ((T.sep.regions s).map T.region)) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [table,List.map_map]
    unfold dissectionSize
    apply bits_map le_rfl
    intro a ha
    let r := T.sep.branches
    have hs := (safe T.w (T.sep.system s) (n+1) ha).1
    rw [next_eq _ _ _ ha] at hs
    let b := step T.w r (table T.w (T.sep.regions s) r n) a
    change b ⊆ a at hs
    change bits (T.region a,T.region b) ≤ _
    rw [bits_pair]
    have hm := bits_mem (List.mem_map_of_mem ha (f := T.region))
    apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) _)
    have hlen : (T.region b).length ≤ (T.region a).length := by
      simpa only [Division.region,packed_length] using Finset.card_le_card hs
    have hsub : T.region b ⊆ T.region a := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      exact (packed_mem _ _ _).mpr (hs ((mem_ordered _ _ _).mp hi))
    apply (bits_subset hlen hsub).trans
    apply Nat.mul_le_mul
    · exact (length_le_length_encList code _).trans hm
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) _


theorem CanSplit.table (h : CanSplit e P) (hs : RegionOf e P s)
    {n : Ω → ℕ} (hn : Runs e n) : RowOf e P (fun x =>
      Dissection.table (P x).w ((P x).sep.regions (s x)) (P x).sep.branches (n x)) := by
  let L := fun x => (P x).sep.regions (s x)
  let row := fun x => Dissection.table (P x).w (L x) (P x).sep.branches
  let state := fun x i => (row x i).map (P x).line
  let c := iterInput e n state
  let Q := fun u : Lap n => P u.w
  have g : Regions e P L := h.regions hs
  have hh : CanSplit c Q := h.pull Lap.w (Runs.input c).fst.fst
  have hg : Regions c Q (fun u => L u.w) := g.outer
  have old : RowOf c Q (fun u => row u.w u.i) := Runs.prev
  have next : Runs c (fun u => state u.w (u.i+1)) := by
    let d := Runtime.read (fun u : Lap n => L u.w) c (fun u => (Q u).region)
    have ho : RowOf d (fun u => Q u.w) (fun u => row u.w.w u.w.i) := old.capture
    have hu : RegionOf d (fun u => Q u.w) (fun u => u.item) := Runs.item _ _ _
    have ht : CanSplit d (fun u => Q u.w) := hh.capture
    exact Scan.mapTo hg (fun u a => (a,Dissection.step (Q u).w (Q u).sep.branches
      (row u.w u.i) a)) (fun u => (Q u).line) (hu.pair (ht.step ho hu))
  have size : Bound e (fun x => dissectionSize (L x).length (bits ((L x).map (P x).region))) := by
    have pair := ((PolyBounded.const 2).mul g.size).add (.const 1)
    exact (Scan.count g).bound.mul
      (((PolyBounded.const 2).mul (pair.add (g.size.mul pair))).add (.const 1))
  exact hn.iter state (.const []) next size (fun x i _ => Division.row_size _ _ _)

theorem CanSplit.choose (h : CanSplit e P) (hs : RegionOf e P s) :
    RegionOf e P (fun x => (P x).sep.choose (P x).w (s x)) :=
  (h.table hs (HasSet.card hs)).read hs

end Split

end SAP.Runtime
