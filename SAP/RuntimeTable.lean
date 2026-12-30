/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSolve

@[expose] public section

/-! # A guarded polynomial-time computation of the dissection table -/
namespace SAP.Runtime
open Dissection Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {Ω : Type 1} {R A : Type} [Code R] [Code A] [DecidableEq A]
    {e : Ω → R} {P : Ω → Stock A}
    {s t : ∀ x, Region (P x).I} {r : ∀ x, Rule (P x).I}
    {l : ∀ x, List (Region (P x).I)} {ps : ∀ x, Proposals (P x).I}



def dissectionSize (n b : ℕ) := n * (2*(2*b+1 + b*(2*b+1))+1)

omit [DecidableEq A] in
theorem Stock.row_size (T : Stock A) (L : List (Region T.I)) (M : Proposals T.I) (n : ℕ) :
    bits ((table T.C.weight L (Dissection.compile T.C.ok L M) n).map T.line) ≤
      dissectionSize L.length (bits (L.map T.region)) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [table,List.map_map]
    unfold dissectionSize
    apply bits_map le_rfl
    intro a ha
    let r := compile T.C.ok L M
    have hs := (safe T.C.weight (compiled (ps := M) T.C.symm) (n+1) ha).1
    rw [next_eq _ _ _ ha] at hs
    let b := step T.C.weight r (table T.C.weight L r n) a
    change b ⊆ a at hs
    change bits (T.region a,T.region b) ≤ _
    rw [bits_pair]
    have hm := bits_mem (List.mem_map_of_mem ha (f := T.region))
    apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) _)
    have hlen : (T.region b).length ≤ (T.region a).length := by
      simpa only [Stock.region,packed_length] using Finset.card_le_card hs
    have hsub : T.region b ⊆ T.region a := by
      intro c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      exact (packed_mem _ _ _).mpr (hs ((mem_ordered _ _ _).mp hi))
    apply (bits_subset hlen hsub).trans
    apply Nat.mul_le_mul
    · exact (length_le_length_encList code _).trans hm
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) _

theorem HasOffers.table (f : HasOffers e P ps) (g : HasRegions e P l)
    {n : Ω → ℕ} (h : Runs e n) : HasRow e P (fun x =>
      Dissection.table (P x).C.weight (l x) (Dissection.compile (P x).C.ok (l x) (ps x)) (n x)) := by
  let row := fun x => Dissection.table (P x).C.weight (l x) (Dissection.compile (P x).C.ok (l x) (ps x))
  let state := fun x (u : List ℕ) => (row x u.length).map (P x).line
  let ls := fun x => List.range (n x)
  let c := stepInput ls e (fun _ i => i) state
  let Q := fun u : Tick ls => P u.w
  have next : Runs c (fun u => state u.w (u.seen ++ [u.item])) := by
    have old : HasRow c Q (fun u => row u.w u.seen.length) := Runs.before
    have gs : HasRegions c Q (fun u => l u.w) := g.prior
    have fs : HasOffers c Q (fun u => ps u.w) := f.prior
    let d := read (fun u => l u.w) c (fun u => (Q u).region)
    have ho : HasRow d (fun u => Q u.w) (fun u => row u.w.w u.w.seen.length) := old.capture
    have hs : HasRegion d (fun u => Q u.w) (fun u => u.item) := Runs.item _ _ _
    have hg : HasRegions d (fun u => Q u.w) (fun u => l u.w.w) := gs.capture
    have hf : HasOffers d (fun u => Q u.w) (fun u => ps u.w.w) := fs.capture
    simp only [state,List.length_append,List.length_singleton]
    unfold row
    rw [show (fun u : Tick ls =>
      (Dissection.table (P u.w).C.weight (l u.w)
       (Dissection.compile (P u.w).C.ok (l u.w) (ps u.w)) (u.seen.length+1)).map (P u.w).line)
        = (fun u => ((l u.w).map (fun a =>
          (a,Dissection.step (Q u).C.weight (Dissection.compile (Q u).C.ok (l u.w) (ps u.w))
            (row u.w u.seen.length) a))).map (Q u).line) by rfl]
    apply Scan.mapTo gs
    exact hs.pair (ho.step hs hg hf)
  have size : Bound e (fun x => dissectionSize (l x).length (bits ((l x).map (P x).region))) := by
    have pair := ((PolyBounded.const 2).mul g.size).add (.const 1)
    exact (Scan.count g).bound.mul
      (((PolyBounded.const 2).mul (pair.add (g.size.mul pair))).add (.const 1))
  refine (Scan.fold h.range.records state (.const []) next size ?_).congr ?_
  · intro x u _
    exact Stock.row_size _ _ _ _
  · intro x
    simp [state, row]

theorem HasOffers.optimize (f : HasOffers e P ps) (g : HasRegions e P l)
    (k : HasRegion e P s) (hd : HasInput e (fun x => (P x).D)) :
    HasAnswer e (fun x => (P x).D) (fun x => (P x).C.optimize (s x) (l x) (ps x)) :=
  ((f.table (Scan.cons g k) (HasSet.card k)).read k).answer hd

end SAP.Runtime
