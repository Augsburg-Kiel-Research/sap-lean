/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeVector
public import SAP.CellsTimeFill

@[expose] public section

/-! Reading the accepted job and cell pairs from a planner history. -/
namespace SAP.Runtime
open Cells


open Fixed.Config

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}
    {l : ∀ x, History (D x).Label (k x)}
    {i : ∀ x, (D x).Label} {c : ∀ x, Fin (k x)}

abbrev HasPicks (e : Ω → R) (D : Ω → Source) {k : Ω → ℕ}
    (l : ∀ x, History (D x).Label (k x)) :=
  Scan e l (fun x => (D x).pick (k x))

theorem Source.pick_inj (D : Source) (k : ℕ) : Function.Injective (D.pick k) :=
  fun _ _ h => Prod.ext (D.job_inj (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

theorem HasPicks.jobs (h : HasPicks e D l) :
    HasJobs e D (fun x => (l x).map Prod.fst) :=
  Scan.mapTo h (fun _ => Prod.fst) (fun x => (D x).job) (Runs.item _ _ _).fst

theorem HasPicks.mem (h : HasPicks e D l) (hi : HasJob e D i)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => decide ((i x,c x) ∈ l x)) :=
  Scan.mem h (fun x => (D x).pick_inj (k x)) (i := fun x => (i x,c x)) (hi.pair hc)

theorem HasJobs.nodup {xs : ∀ x, List (D x).Label} (h : HasJobs e D xs) :
    Runs e (fun x => decide (xs x).Nodup) := by
  apply (h.dedup.equal h).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.dedup_eq_self,List.nodup_map_iff (D x).job_inj]


theorem Source.pick_lookup (D : Source) (k : ℕ) (l : History D.Label k) (i : D.Label) :
    (D.picks k l).lookup (D.job i) = (assigns l i).map Fin.val := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j,c⟩ := p
    by_cases h : i = j
    · subst j
      simp [picks,pick,assigns]
    have hn : D.job i ≠ D.job j := fun he => h (D.job_inj he)
    simp only [picks,assigns] at ih
    simp only [picks,List.map_cons,pick,assigns,List.lookup_cons,beq_eq_false_iff_ne.mpr h,
      beq_eq_false_iff_ne.mpr hn,ih]

theorem HasPicks.assignments (h : HasPicks e D l) (hd : HasInput e D) :
    HasTab e D (fun x i => (assigns (l x) i).map Fin.val) := by
  apply hd.tab
  apply (h.capture.lookup (Runs.item _ _ _)).congr
  intro u
  exact (D u.w).pick_lookup (k u.w) (l u.w) u.item

end SAP.Runtime
