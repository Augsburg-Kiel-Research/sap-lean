/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowBits

@[expose] public section

/-! Writing the gap expansion as a right fold over consecutive pairs. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

namespace Flow
variable (P : Flow A)

abbrev Stitch := Option P.E × P.E
def stitches (s : Option P.E) (l : List P.E) := (s :: l.map some).zip l
def ending (s : Option P.E) (l : List P.E) := (s :: l.map some).reverse.headD none
def stitch (z : P.Stitch) := (z.1.toList.map P.key, P.key z.2)
def part (g : P.Table) (s t : Option P.E) := (g s t).getD (Layers.empty P.D.Label P.E)
def splice (g : P.Table) (z : P.Stitch) (v : P.Sol) :=
  Layers.bridge (P.part g z.1 (some z.2)) z.2 v

omit [Code A] in
theorem fill_eq (g : P.Table) (s t : Option P.E) (l : List P.E) :
    (P.stitches s l).foldr (P.splice g) (P.part g (P.ending s l) t) = Layers.fill g s t l := by
  induction l generalizing s with
  | nil => simp [stitches,ending,part,Layers.fill]
  | cons i l ih =>
    have he : P.ending s (i::l) = P.ending (some i) l := by
      unfold ending
      rw [List.reverse_cons]
      simp
    rw [he,Layers.fill,← ih (some i)]
    rfl

omit [Code A] in
theorem part_bound (g : P.Table) (b : ℕ) (hg : P.Compact b g) (hb : bits (0:ℚ) ≤ b)
    (s t : Option P.E) :
    (P.part g s t).route.length ≤ P.m ∧ ∀ i, bits ((P.part g s t).body.addr i) ≤ b := by
  unfold part
  cases h : g s t with
  | none => exact ⟨Nat.zero_le _,fun _ => hb⟩
  | some v => exact hg s t v h

omit [Code A] in
theorem fold_bound (g : P.Table) (b : ℕ) (hg : P.Compact b g) (hb : bits (0:ℚ) ≤ b)
    (s t : Option P.E) (u : List P.Stitch) :
    let v := u.foldr (P.splice g) (P.part g s t)
    v.route.length ≤ (u.length+1)*(P.m+1) ∧ ∀ i, bits (v.body.addr i) ≤ b := by
  induction u with
  | nil =>
    obtain ⟨hn,ha⟩ := P.part_bound g b hg hb s t
    exact ⟨by simpa using hn.trans (Nat.le_succ P.m),ha⟩
  | cons z u ih =>
    obtain ⟨hn,ha⟩ := P.part_bound g b hg hb z.1 (some z.2)
    obtain ⟨hn',hb'⟩ := ih
    constructor
    · simp only [List.foldr_cons,splice,Layers.bridge,List.length_append,List.length_cons]
      rw [Nat.succ_mul]
      omega
    · intro i
      simp only [List.foldr_cons,splice,Layers.bridge,combine]
      split
      · exact ha i
      · exact hb' i

end Flow


theorem HasNodes.ends (h : HasNodes e F l) (hs : HasEnd e F s) :
    Scan e (fun x => s x :: (l x).map some) (fun x => singletonKey (F x).key) :=
  Scan.cons (Scan.mapTo h _ _ (Runs.item _ _ _).single) hs

theorem HasNodes.ending (h : HasNodes e F l) (hs : HasEnd e F s) :
    HasEnd e F (fun x => (F x).ending (s x) (l x)) := by
  apply ((Scan.reverse (HasNodes.ends h hs)).headD (.const [])).congr
  intro x
  dsimp only [Flow.ending]
  cases (s x :: (l x).map some).reverse <;> rfl

theorem HasNodes.stitches (h : HasNodes e F l) (hs : HasEnd e F s) :
    Scan e (fun x => (F x).stitches (s x) (l x)) (fun x => (F x).stitch) := by
  apply ((HasNodes.ends h hs).zip h).congr
  intro x
  dsimp only [Flow.stitches]
  generalize (s x :: (l x).map some) = z
  generalize l x = u
  induction z generalizing u with
  | nil => simp
  | cons i z ih => cases u <;> simp [ih]; rfl

end Low

end SAP.Runtime
