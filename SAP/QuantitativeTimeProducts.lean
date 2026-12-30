/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTileMenu

@[expose] public section

/-! Products, natural ranges and selecting a unique element from an encoded set. -/
namespace SAP.Runtime
open Finset

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I J : Ω → Type} {e : Ω → R} {a : ∀ x, I x ↪ A} {b : ∀ x, J x ↪ B}
    {s : ∀ x, Finset (I x)} {t : ∀ x, Finset (J x)}

theorem HasSet.pairs [DecidableEq A] [DecidableEq B] [∀ x, DecidableEq (I x)]
    [∀ x, DecidableEq (J x)] (h : HasSet e a s) (k : HasSet e b t) :
    HasSet e (fun x => (a x).prodMap (b x)) (fun x => s x ×ˢ t x) := by
  let c := setRead s e a
  have kj : HasSet c (fun u => b u.w) (fun u => t u.w) := k.capture
  have hi : Runs c (fun u => a u.w u.item) := HasSet.item
  apply (h.biUnion (b := fun x => (a x).prodMap (b x))
    (fun x i => (t x).image (Prod.mk i))
    (kj.image _ (hi.capture.pair HasSet.item))).congr
  intro x
  apply congrArg (pack ((a x).prodMap (b x)))
  ext ⟨i,j⟩
  simp

theorem HasSet.only [Inhabited A] (h : HasSet e a s) {i : ∀ x, I x}
    (hi : ∀ x, i x ∈ s x) (unique : ∀ x j, j ∈ s x → j = i x) :
    Runs e (fun x => a x (i x)) := by
  apply (h.headD (.const default)).congr
  intro x
  change ((ordered (a x) (s x)).map (a x)).headD default = _
  have hx := (mem_ordered (a x) (s x) (i x)).mpr (hi x)
  cases hv : ordered (a x) (s x) with
  | nil => simp [hv] at hx
  | cons j l =>
    rw [unique x j ((mem_ordered (a x) (s x) j).mp (by rw [hv];simp))]
    rfl

theorem HasSet.nonempty (h : HasSet e a s) :
    Runs e (fun x => decide ((s x).Nonempty)) := by
  apply ((Runs.const 0).ltN (HasSet.card h)).congr
  intro x
  simp [Finset.card_pos]

theorem Runs.asRange {n : Ω → ℕ} (h : Runs e n) :
    HasSet e (fun _ => Function.Embedding.refl ℕ) (fun x => Finset.range (n x)) := by
  apply (Scan.toSet (a := fun _ => Function.Embedding.refl ℕ) h.range.records).congr
  intro x
  apply congrArg (pack _)
  ext
  simp

end SAP.Runtime
