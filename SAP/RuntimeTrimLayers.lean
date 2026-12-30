/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimNarrow

@[expose] public section

/-! # Finite prefixes of the reversed chain of bands -/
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

def strip (ns : List ℤ) (k : ℕ) := (ns.reverse.take k).reverse

def ceilingAt (r : ℚ) (ns : List ℤ) (k : ℕ) := ((ns.reverse.map low).drop k).headD r

theorem ceiling_last (r : ℚ) (ns : List ℤ) : ceilingAt r ns ns.length = r := by
  simp [ceilingAt]

theorem strip_last (ns : List ℤ) : strip ns ns.length = ns := by
  rw [strip,List.take_of_length_le (by simp),List.reverse_reverse]

theorem strip_succ {ns : List ℤ} {k : ℕ} (h : k < ns.reverse.length) :
    strip ns (k+1) = ns.reverse[k] :: strip ns k := by
  simp [strip,List.take_succ_eq_append_getElem h]

theorem ceiling_next {ns : List ℤ} {k : ℕ} (h : k < ns.reverse.length) (r : ℚ) :
    ceilingAt r ns k = low ns.reverse[k] := by
  rw [ceilingAt,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

theorem strip_steps {ns : List ℤ} {z r : ℚ} (hs : Steps z r ns) (k : ℕ) (hk : k ≤ ns.length) :
    Steps z (ceilingAt r ns k) (strip ns k) := by
  induction ns generalizing r with
  | nil => simpa [strip,ceilingAt] using hs
  | cons i ns ih =>
    rcases lt_or_eq_of_le hk with h|h
    · have ht : k ≤ ns.reverse.length := by simpa using h
      have hh : k ≤ (ns.reverse.map low).length := by simpa using h
      rw [strip,ceilingAt,List.reverse_cons,List.map_append,List.map_singleton,
        List.take_append_of_le_length ht,List.drop_append_of_le_length hh]
      have he : (((ns.reverse.map low).drop k) ++ [low i]).headD r = ceilingAt (low i) ns k := by
        unfold ceilingAt
        cases (ns.reverse.map low).drop k <;> rfl
      rw [he]
      exact ih hs.tail (by simpa using ht)
    · rw [h,strip_last,ceiling_last]
      exact hs

theorem run_ceiling (hr : Runs e roof) (hl : Runs e ns) (hk : Runs e k) :
    Runs e (fun x => ceilingAt (roof x) (ns x) (k x)) :=
  ((hl.reverse.select (fun _ i => low i) Runs.slot.low).drop hk).headD hr

namespace Book
variable (T : Book S W) (z : ℚ) (F : ℤ → T.Matrix) (ns : List ℤ)

def layer (k : ℕ) :=
  chain T.survey T.D.X z F (strip ns k) (ceilingAt z ns k)

def stack (k : ℕ) := (T.layer z F ns k).map T.cell

omit [Code S] in
theorem layer_succ {k : ℕ} (h : k < ns.reverse.length) :
    T.layer z F ns (k+1) =
      let i := ns.reverse[k]
      let r := ceilingAt z ns (k+1)
      let p := merge T.survey T.D.X (T.layer z F ns k) (F i)
      if high z i < r then merge T.survey T.D.X p (gap T.survey (high z i) r) else p := by
  rw [layer,strip_succ h,chain,layer,ceiling_next h]

end Book
end Low
end SAP.Runtime
