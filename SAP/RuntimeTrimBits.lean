/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimUnit
public import SAP.CellsTimeStack

@[expose] public section

/-! # Space bounds for matrices whose routes and job addresses are bounded -/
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


open Turing.MultiTapeTM
open Trim.Matrix
namespace Book
variable (T : Book S W)

def Short (b : ℕ) (p : T.Piece) := ∀ i, bits (p.jobs.addr i) ≤ b

def Limited (b : ℕ) (M : T.Matrix) := ∀ a c p, ((a,c),p) ∈ M → T.Short b p

def pieceSize (b : ℕ) := 2*T.limit+1 + T.D.ids.length * (2*(3+b)+1)

def stateSize := bits (T.survey.states.map T.key)

def matrixSize (b : ℕ) :=
  T.survey.states.length * T.survey.states.length *
    (2 * ((2*(2*T.stateSize+1+T.stateSize)+1) + T.pieceSize b) + 1)

variable {T} {m : ℕ} {u t : T.Piece} {G H : T.Matrix}

omit [Code S] in
theorem Short.fill (h : T.Short m u) (k : T.Short m t) :
    T.Short m (T.survey.fill u t) := by
  intro i
  simp only [Survey.fill,Rows.join]
  split
  · exact h _
  exact k _

omit [Code S] in
theorem Limited.gap {l r : ℚ} (h : bits (0:ℚ) ≤ m) :
    T.Limited m (Trim.Matrix.gap T.survey l r) := by
  intro a c p hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (mem_tabulate.mp hp).2.2
  exact fun _ => h

omit [Code S] in
theorem Limited.merge (h : T.Limited m G) (k : T.Limited m H) :
    T.Limited m (Trim.Matrix.merge T.survey T.D.X G H) := by
  intro a c p hp
  have hh := Option.mem_toList.mp (mem_tabulate.mp hp).2.2
  obtain ⟨b,_,u,v,hu,hv,rfl⟩ := mem_via.mp (List.argmax_mem hh)
  exact (h _ _ _ hu).fill (k _ _ _ hv)

omit [Code S] in
theorem Limited.best {ls : List T.Matrix} (h : ∀ M ∈ ls, T.Limited m M) :
    T.Limited m (Trim.Matrix.best T.survey T.D.X ls) := by
  intro a c p hp
  have hh := Option.mem_toList.mp (mem_tabulate.mp hp).2.2
  obtain ⟨M,hm,hp'⟩ := List.mem_flatten.mp (mem_get.mp (List.argmax_mem hh))
  exact h _ hm _ _ _ hp'

omit [Code S] in
theorem Short.bits_le {l r : ℚ} {a c : T.σ} (h : T.Short m u)
    (hp : T.survey.Path l r a c u.route) :
    bits (T.piece u) ≤ T.pieceSize m := by
  rw [piece,bits_pair]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (T.bound hp)) _)
    (T.D.answer_bits _ _ h)

theorem key_bits {a : T.σ} (ha : a ∈ T.survey.states) :
    bits (T.key a) ≤ T.stateSize := bits_mem (List.mem_map_of_mem ha)

theorem Limited.bits_le {l r roof : ℚ} (h : T.Limited m G)
    (hs : Sound T.survey T.D.X T.test roof l r G)
    (hl : G.length ≤ T.survey.states.length*T.survey.states.length) :
    bits (G.map T.cell) ≤ T.matrixSize m := by
  apply bits_map hl
  rintro ⟨⟨a,c⟩,p⟩ hp
  have hq := (hs a c p hp).path
  have hu := key_bits (T := T) (T.survey.first hq).1
  have hv := key_bits (T := T) (T.survey.last hq).1
  have hh := (h _ _ _ hp).bits_le hq
  change bits ((T.key a,T.key c),T.piece p) ≤ _
  rw [bits_pair,bits_pair]
  omega

end Book

theorem HasBook.pieceSize (h : HasBook e P) {t : Ω → ℕ} (ht : Bound e t) :
    Bound e (fun x => (P x).pieceSize (t x)) :=
  (((PolyBounded.const 2).mul h.limit).add (.const 1)).add (h.data.num.bound.mul
    (((PolyBounded.const 2).mul ((PolyBounded.const 3).add ht)).add (.const 1)))

theorem HasBook.matrixSize (h : HasBook e P) {t : Ω → ℕ} (ht : Bound e t) :
    Bound e (fun x => (P x).matrixSize (t x)) := by
  have hs := h.states.size
  have hu := (((PolyBounded.const 2).mul hs).add (.const 1)).add hs
  have hv := (((PolyBounded.const 2).mul hu).add (.const 1)).add (h.pieceSize ht)
  have hn := (Scan.count h.states).bound
  exact (hn.mul hn).mul (((PolyBounded.const 2).mul hv).add (.const 1))

end Low
end SAP.Runtime
