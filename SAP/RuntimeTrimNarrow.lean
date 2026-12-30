/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimCache
public import SAP.RuntimeIteration

@[expose] public section

/-! # Polynomial cache capacity for every narrow-band prefix -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}


open Trim.Matrix Turing.MultiTapeTM
namespace Book
variable (T : Book S W) (z : ℚ) (j : ℤ) (V : Finset ℚ)

def cutSize := bits (0:ℚ) + bits ((T.plan z j V).cuts)

omit [Code S] in
theorem table_limited (k : ℕ) (u : ℚ) :
    T.Limited (T.cutSize z j V) ((T.plan z j V).table k u) := by
  let G := T.plan z j V
  have hh : bits (0:ℚ) ≤ T.cutSize z j V := Nat.le_add_right _ _
  induction k generalizing u with
  | zero => exact Limited.gap hh
  | succ k ih =>
    rw [Narrow.Plan.unfold_table]
    apply Limited.best
    intro M hM
    rcases List.mem_cons.mp hM with rfl|hm
    · exact Limited.gap hh
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    have hu : t.2 - T.D.X.height t.1 ∈ G.cuts :=
      List.mem_map.mpr ⟨t,(List.mem_filter.mp ht).1,rfl⟩
    apply (ih _).merge
    intro a c p hp
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp (mem_tabulate.mp hp).2.2
    split at h
    · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact fun _ => (bits_mem hu).trans (Nat.le_add_left _ _)
    · simp at h

def cacheSize :=
  let keys := T.cutList z j V
  bits (T.cache z j V 0) +
    keys.length * (2 * (2 * bits keys + 1 + T.matrixSize (T.cutSize z j V)) + 1)

theorem cache_size (k : ℕ) : bits (T.cache z j V k) ≤ T.cacheSize z j V := by
  cases k with
  | zero => exact Nat.le_add_right _ _
  | succ k =>
    apply Nat.le_add_left_of_le
    apply bits_map le_rfl
    intro u hu
    rw [bits_pair]
    apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bits_mem hu)) _)
    apply (T.table_limited z j V (k+1) u).bits_le ((T.plan z j V).sound (k+1) u)
    rw [Narrow.Plan.unfold_table]
    exact best_size _ _ _

end Book

theorem HasBook.cacheSize (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) :
    Bound e (fun x => (P x).cacheSize (roof x) (n x) (V x)) := by
  have hk := h.cutList hr hn hv
  have hb := (PolyBounded.const (bits (0:ℚ))).add (h.cuts hv roof n).size
  have ht := (((PolyBounded.const 2).mul hk.size).add (.const 1)).add (h.matrixSize hb)
  exact (h.cacheZero hr hn hv).size.add (hk.count.bound.mul
    (((PolyBounded.const 2).mul ht).add (.const 1)))

theorem HasBook.narrow (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) :
    HasMatrix e P (fun x => Narrow.solve (P x).survey (P x).D.X (P x).test
      (roof x) (n x) (V x)) := by
  let k := fun x => Fintype.card (P x).D.Label
  let c := fun x => (P x).cache (roof x) (n x) (V x)
  have hc : HasCache e P roof n V k := by
    refine Runs.iter h.data.card c (h.cacheZero hr hn hv) ?_ (h.cacheSize hr hn hv)
      (fun x i _ => (P x).cache_size _ _ _ i)
    exact (h.pull Lap.w (Runs.input (iterInput e k c)).fst.fst).cacheStep
      hr.outer hn.outer hv.outer (k := Lap.i) Runs.prev
  exact hc.read (hr.high hn) fun _ => List.mem_cons_self

theorem HasBook.withShort (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) (hm : HasMatrix e P M) :
    HasMatrix e P (fun x => Trim.Matrix.withShort (P x).survey (P x).D.X (P x).test
      (roof x) (n x) (V x) (M x)) :=
  h.best (Runs.cons (h.narrow hr hn hv) hm.single)

end Low
end SAP.Runtime
