/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimBits

@[expose] public section

/-! # Candidate lower endpoints for the guarded-interval program -/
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


open Trim.Matrix
namespace Book
variable (T : Book S W)
abbrev plan (z : ℚ) (j : ℤ) (V : Finset ℚ) :=
  Narrow.Plan.mk T.survey T.D.X T.test z (low j) V

def cutList (z : ℚ) (j : ℤ) (V : Finset ℚ) :=
  high z j :: (T.plan z j V).cuts

def cache (z : ℚ) (j : ℤ) (V : Finset ℚ) (k : ℕ) :=
  (T.cutList z j V).map fun u => (u,((T.plan z j V).table k u).map T.cell)
end Book

abbrev HasPoints (e : Ω → R) (P : Ω → Book S W) (l : ∀ x, List ((P x).D.Label × ℚ)) :=
  Scan e l (fun x z => ((P x).D.job z.1,z.2))

abbrev HasCache (e : Ω → R) (P : Ω → Book S W) (roof : Ω → ℚ) (n : Ω → ℤ)
    (V : Ω → Finset ℚ) (k : Ω → ℕ) :=
  Runs e (fun x => (P x).cache (roof x) (n x) (V x) (k x))

theorem HasBook.names (h : HasBook e P) (hv : Rationals e V)
    (roof : Ω → ℚ) (n : Ω → ℤ) :
    HasPoints e P (fun x => ((P x).plan (roof x) (n x) (V x)).names) :=
  (allJobs h.data).sorted.product hv.sorted.records

theorem HasBook.cuts (h : HasBook e P) (hv : Rationals e V)
    (roof : Ω → ℚ) (n : Ω → ℤ) :
    Runs e (fun x => ((P x).plan (roof x) (n x) (V x)).cuts) := by
  apply Scan.map (h.names hv roof n)
  exact (Runs.item _ _ _).snd.sub (HasJob.height (Runs.item _ _ _).fst)

theorem HasBook.cutList (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) :
    Runs e (fun x => (P x).cutList (roof x) (n x) (V x)) :=
  (hr.high hn).cons (h.cuts hv roof n)

theorem HasBook.eligible (h : HasBook e P) (hr : Runs e roof) (hn : Runs e n)
    (hv : Rationals e V) (hu : Runs e r) :
    HasPoints e P (fun x =>
      let G := (P x).plan (roof x) (n x) (V x)
      G.names.filter (G.eligible (r x))) := by
  let c := read (fun x => ((P x).plan (roof x) (n x) (V x)).names) e
    (fun x z => ((P x).D.job z.1,z.2))
  have hi : HasJob c (fun u => (P u.w).D) (fun u => u.item.1) := (Runs.item _ _ _).fst
  have hw : Runs c (fun u => u.item.2) := (Runs.item _ _ _).snd
  have hl := hw.sub hi.height
  apply Scan.filter (h.names hv roof n)
  exact (hn.low.capture.le hl).conj ((hw.le hu.capture).conj (hl.lt hr.capture))

omit [Code B] in
private theorem lookup_cut {f : ℚ → B} {l : List ℚ} {t : ℚ} (ht : t ∈ l) :
    (l.map fun r => (r,f r)).lookup t = some (f t) := by
  induction l with
  | nil => simp at ht
  | cons r rs ih =>
    by_cases h : t = r
    · simp [h]
    · simp [List.lookup_cons,show (t == r) = false from beq_eq_false_iff_ne.mpr h,ih ((List.mem_cons.mp ht).resolve_left h)]

theorem HasCache.read {k : Ω → ℕ} (h : HasCache e P roof n V k)
    (hu : Runs e r) (hm : ∀ x, r x ∈ (P x).cutList (roof x) (n x) (V x)) :
    HasMatrix e P (fun x => ((P x).plan (roof x) (n x) (V x)).table (k x) (r x)) := by
  apply ((h.lookup hu).getD (.const [])).congr
  intro x
  rw [Book.cache,lookup_cut (hm x)]
  rfl

end Low
end SAP.Runtime
