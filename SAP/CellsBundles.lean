/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMarksOutput

@[expose] public section

/-!
# Exact reservations of multiple cells

In the comparison by inward position, one explicit body occupies all
cells that meet its interior. A task may reserve an entire bundle of
cells, take a single fractional cell, or be absent. This construction
adds one expiration time per cell to any layered reward network with a
transition that leaves all previous reservations intact.
-/
namespace SAP.Cells
structure Bundles (ι α : Type) (k : ℕ) where
  choices : ι → List α
  covers : ι → α → Fin k → Bool

namespace Bundles
variable {ι α σ E : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (N : Network ι σ E k) (B : Bundles ι α k)

abbrev Expiry (m k : ℕ) := Fin k → Fin (m+1)

def clocks (m : ℕ) : (k : ℕ) → List (Expiry m k)
  | 0 => [Fin.elim0]
  | k+1 => (clocks m k).flatMap fun t => (List.finRange (m+1)).map fun n => Fin.cons n t

theorem mem_clocks (v : Expiry m k) : v ∈ clocks m k := by
  induction k with
  | zero =>
    rw [clocks,List.mem_singleton]
    funext c
    exact Fin.elim0 c
  | succ k ih =>
    let w : Expiry m k := fun c => v c.succ
    refine List.mem_flatMap.mpr ⟨w,ih w,List.mem_map.mpr ⟨v 0,List.mem_finRange _,?_⟩⟩
    funext c
    cases c using Fin.cases <;> simp [w]

theorem length_clocks (m k : ℕ) : (clocks m k).length = (m+1)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [clocks,List.length_flatMap,List.length_map,List.length_finRange,
      List.map_const',List.sum_replicate_nat,ih,pow_succ]

structure Arc (ι α E : Type) (m k : ℕ) where
  task : ι
  raw : E
  input : Expiry m k
  bundle : Option α
deriving DecidableEq

def takes (i : ι) (u : Option α) (c : Fin k) := u.any fun p => B.covers i p c

def next (v : Expiry m k) (i : ι) (u : Option α) : Expiry m k :=
  fun c => if B.takes i u c then ⟨T.last i+1,Nat.succ_lt_succ (T.ends i)⟩ else v c

theorem next_le (v : Expiry m k) (i : ι) (u : Option α)
    (h : ∀ c, B.takes i u c → (v c).val ≤ T.first i) (c : Fin k) (r : ℕ) :
    (B.next T v i u c).val ≤ r ↔
      (v c).val ≤ r ∧ (B.takes i u c → T.last i < r) := by
  by_cases hc : B.takes i u c
  · have := (h c hc).trans (T.length i)
    simp only [next,hc,ite_true,true_implies]
    omega
  · simp [next,hc]

def test (v : Expiry m k) (i : ι) (e : E) (u : Option α) : Prop :=
  (∀ c, (v c).val ≤ N.limit e c) ∧
  ∀ c, B.takes i u c → N.allowed e c ∧ (v c).val ≤ T.first i

instance testDec (v : Expiry m k) (i : ι) (e : E) (u : Option α) :
    Decidable (B.test T N v i e u) := by unfold test; infer_instance

def edges (i : ι) (s : σ × Expiry m k) :=
  (N.edges i s.1).flatMap fun e =>
    ((none :: (B.choices i).map some).filter fun u => decide (B.test T N s.2 i e u)).map
      fun u => (⟨i,e,s.2,u⟩ : Arc ι α E m k)

def Idle (N : Network ι σ E k) (m : ℕ) : Prop :=
  ∀ i s, ∃ e ∈ N.edges i s, ∀ c, m ≤ N.limit e c

def network (idle : Idle N m) : Network ι (σ × Expiry m k) (Arc ι α E m k) k where
  start := (N.start,fun _ => 0)
  vertices := N.vertices.product (clocks m k)
  covered s := List.mem_product.mpr ⟨N.covered _,mem_clocks _⟩
  edges := B.edges T N
  total i s := by
    obtain ⟨e,he,h⟩ := idle i s.1
    have ht : B.test T N s.2 i e none :=
      ⟨fun c => (Nat.lt_succ_iff.mp (s.2 c).isLt).trans (h c),by simp [takes]⟩
    exact List.ne_nil_of_mem (a := (⟨i,e,s.2,none⟩ : Arc ι α E m k))
      (List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr
        ⟨none,List.mem_filter.mpr ⟨List.mem_cons_self,decide_eq_true ht⟩,rfl⟩⟩)
  dst a := (N.dst a.raw,B.next T a.input a.task a.bundle)
  limit a c := if B.takes a.task a.bundle c then min (N.limit a.raw c) (T.first a.task)
    else N.limit a.raw c
  allowed a c := a.bundle.isNone && N.allowed a.raw c && decide ((a.input c).val ≤ T.first a.task)
  reward a := N.reward a.raw + if a.bundle.isSome then I.profit a.task else 0

variable (idle : Idle N m)

theorem sizes :
    (B.network T N idle).vertices.length = N.vertices.length*(m+1)^k ∧
    ∀ i s, ((B.network T N idle).edges i s).length ≤
      (N.edges i s.1).length * ((B.choices i).length+1) := by
  refine ⟨?_,?_⟩
  · change (N.vertices ×ˢ clocks m k).length = _
    rw [List.length_product,length_clocks]
  intro i s
  change (B.edges T N i s).length ≤ _
  rw [edges,List.length_flatMap]
  generalize N.edges i s.1 = es
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_map,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm _ ((B.choices i).length+1)]
    refine Nat.add_le_add ?_ (by simpa only [List.length_map] using ih)
    simpa using List.length_filter_le (fun u => decide (B.test T N s.2 i e u))
      (none :: (B.choices i).map some)

theorem edge {i : ι} {s : σ} {v : Expiry m k} {a : Arc ι α E m k} :
    a ∈ (B.network T N idle).edges i (s,v) ↔
      a.task = i ∧ a.input = v ∧ a.raw ∈ N.edges i s ∧
      (∀ p ∈ a.bundle, p ∈ B.choices i) ∧ B.test T N v i a.raw a.bundle := by
  obtain ⟨j,e,w,u⟩ := a
  cases u <;> simp [network,edges,Arc.mk.injEq] <;> grind

theorem limit {i : ι} {c : Fin k} {a : Arc ι α E m k} :
    T.last i < (B.network T N idle).limit a c ↔
      T.last i < N.limit a.raw c ∧ (B.takes a.task a.bundle c → T.last i < T.first a.task) := by
  by_cases h : B.takes a.task a.bundle c <;> simp [network,h,lt_min_iff]

end Bundles

theorem Marks.idle {ι J : Type} {I : Instance ι} {m k : ℕ} {T : Schedule I m}
    (P : Marks T J k) : Bundles.Idle P.network m :=
  fun i s => ⟨⟨i,s,none⟩,List.mem_cons_self,fun _ => le_rfl⟩

end SAP.Cells
