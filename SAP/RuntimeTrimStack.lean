/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimLayers

@[expose] public section

/-! # Space for a chain of optimal transitions across separated bands -/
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

variable {k : Ω → ℕ} {ns : Ω → List ℤ} {F : ∀ x, ℤ → (P x).Matrix}
open Trim.Matrix

namespace Book
variable (T : Book S W) (z : ℚ) (F : ℤ → T.Matrix) (ns : List ℤ)

def Prepared := ∀ n ∈ ns,
  Sound T.survey T.D.X T.test z (low n) (high z n) (F n)

def chainSize :=
  bits (0:ℚ) + bits ((ns.map F).map fun M => M.map T.cell)

def stackSize :=
  bits (T.stack z F ns 0) + T.matrixSize (T.chainSize F ns)

omit [Code S] in
theorem chain_sound {r : ℚ} (hs : Steps z r ns) (hp : T.Prepared z F ns) :
    Sound T.survey T.D.X T.test z 0 r (chain T.survey T.D.X z F ns r) := by
  induction ns generalizing r with
  | nil => exact sound_gap
  | cons i ns ih =>
    have h := ih hs.tail (fun _ hm => hp _ (List.mem_cons_of_mem _ hm))
    obtain ⟨hl,hr⟩ := hs.2.2.2 i List.mem_cons_self
    have hu := low_lt hl
    have hb := h.merge (hp i List.mem_cons_self) (low_pos _).le hu.le
      (hu.trans_le (hr.trans hs.2.1))
    rw [chain]
    split
    next ht =>
      exact hb.merge sound_gap ((low_pos i).le.trans hu.le) hr (ht.trans_le hs.2.1)
    next ht =>
      rwa [le_antisymm hr (le_of_not_gt ht)] at hb

omit [Code S] in
theorem chain_limited {r : ℚ} {m : ℕ} (h : bits (0:ℚ) ≤ m)
    (hp : ∀ i ∈ ns, T.Limited m (F i)) :
    T.Limited m (chain T.survey T.D.X z F ns r) := by
  induction ns generalizing r with
  | nil => exact Limited.gap h
  | cons i ns ih =>
    have hb := (ih (r := low i) (fun _ hm => hp _ (List.mem_cons_of_mem _ hm))).merge
      (hp _ List.mem_cons_self)
    rw [chain]
    split
    · exact hb.merge (Limited.gap h)
    exact hb

theorem chain_cut {i : ℤ} (hi : i ∈ ns) : T.Limited (T.chainSize F ns) (F i) := by
  intro a c p hp j
  have hh : bits (T.cell ((a,c),p)) ≤ bits ((F i).map T.cell) :=
    bits_mem (List.mem_map_of_mem hp)
  have hk : bits ((F i).map T.cell) ≤ bits ((ns.map F).map fun M => M.map T.cell) :=
    bits_mem (List.mem_map_of_mem (List.mem_map_of_mem hi))
  have hm := T.D.addr_bits p.jobs j
  change bits ((T.key a,T.key c),T.path p.route,T.D.answer p.jobs) ≤ _ at hh
  rw [bits_pair,bits_pair,bits_pair] at hh
  exact (hm.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans
    (hh.trans hk)))).trans (Nat.le_add_left _ _)

theorem stack_size (hs : ns ≠ [] → Steps z z ns) (hp : T.Prepared z F ns)
    (k : ℕ) (hk : k ≤ ns.length) : bits (T.stack z F ns k) ≤ T.stackSize z F ns := by
  cases k with
  | zero => exact Nat.le_add_right _ _
  | succ k =>
    have ha := strip_steps (hs (by rintro rfl; simp at hk)) _ hk
    have hm : strip ns (k+1) ⊆ ns := by
      intro i hi
      exact List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp hi))
    have hb := T.chain_limited z F (strip ns (k+1)) (r := ceilingAt z ns (k+1))
      (m := T.chainSize F ns) (Nat.le_add_right _ _) fun i hi => T.chain_cut F ns (hm hi)
    apply Nat.le_add_left_of_le
    apply hb.bits_le (T.chain_sound z F _ ha (fun i hi => hp _ (hm hi)))
    rw [strip_succ (by simpa using hk),chain]
    split <;> exact merge_size _ _ _ _

end Book
end Low
end SAP.Runtime
