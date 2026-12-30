/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-! A reference solver for small instances. The exact DSA sweep on a common
denominator can take time exponential in the input bit length. This module
also proves attainment of the SAP optimum with rational addresses. -/
namespace SAP
variable {ι : Type}

/-- Labels outside the selection have no effect, regardless of their bottom. -/
structure Answer (ι : Type) where
  tasks : Finset ι
  addr : ι → ℚ

namespace Instance

def Valid (X : Instance ι) (a : Answer ι) : Prop :=
  X.Fits a.tasks (fun i => (a.addr i : ℝ))

def Optimal (X : Instance ι) (a : Answer ι) : Prop :=
  X.Valid a ∧ ∀ t, X.Feasible t → X.value t ≤ X.value a.tasks

def skip : Answer ι := ⟨∅, fun _ => 0⟩

variable (X : Instance ι)

theorem skip_valid : X.Valid skip := by simpa [Valid,skip] using X.empty

def better (a b : Answer ι) : Answer ι :=
  if X.value a.tasks ≤ X.value b.tasks then b else a

def best : List (Answer ι) → Answer ι
  | [] => skip
  | a :: as => X.better a (best as)

theorem best_valid {as : List (Answer ι)} (h : ∀ a ∈ as, X.Valid a) :
    X.Valid (X.best as) := by
  induction as with
  | nil => exact X.skip_valid
  | cons a as ih =>
    rw [best,better]
    split
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    · exact h a List.mem_cons_self

theorem le_best {as : List (Answer ι)} {a : Answer ι} (h : a ∈ as) :
    X.value a.tasks ≤ X.value (X.best as).tasks := by
  induction as with
  | nil => simp at h
  | cons b bs ih =>
    rw [best,better]
    rcases List.mem_cons.mp h with rfl | hm
    · split <;> first | assumption | exact le_rfl
    · split
      · exact ih hm
      · exact (ih hm).trans (le_of_not_ge (by assumption))

variable [DecidableEq ι]

def labels (xs : List ι) : List ↥xs.toFinset :=
  xs.attachWith (· ∈ xs.toFinset) (fun _ h => List.mem_toFinset.mpr h)

def extend (s : Finset ι) (x : s → ℚ) (i : ι) : ℚ := if h : i ∈ s then x ⟨i,h⟩ else 0

def trial (xs : List ι) : Answer ι :=
  match (X.selected xs.toFinset).rationalSearch (labels xs) with
  | none => skip
  | some (c,x) => if c ≤ X.capacity then ⟨xs.toFinset,extend xs.toFinset x⟩ else skip

theorem trial_spec {xs : List ι} (hn : xs.Nodup) :
    X.Valid (X.trial xs) ∧ (X.Feasible xs.toFinset → (X.trial xs).tasks = xs.toFinset) := by
  have lab : (labels xs).Nodup := List.nodup_attachWith.mpr hn
  have all : ∀ i, i ∈ labels xs :=
    fun i => (List.mem_attachWith _ i).mpr (List.mem_toFinset.mp i.property)
  obtain ⟨c,x,e,hx,hmin⟩ := (X.selected xs.toFinset).rationalSearch_optimal lab all
  rw [trial,e]
  dsimp only
  split
  next hc =>
    refine ⟨?_,fun _ => rfl⟩
    apply Fits.of_dsa
    have ext : (fun i : ↥xs.toFinset => (extend xs.toFinset x i : ℝ)) =
        (fun i => (x i : ℝ)) := by
      funext i
      simp [extend,i.property]
    exact ext.symm ▸ hx.mono (Rat.cast_le.mpr hc)
  next hc =>
    refine ⟨X.skip_valid,?_⟩
    rintro ⟨y,hy⟩
    exact (hc (Rat.cast_le.mp (hmin _ ⟨_,hy.dsa⟩))).elim

/-- All subsets are tried. The search for bottoms always uses the input order. -/
def exactSolve (ids : List ι) : Answer ι := X.best (ids.sublists.map X.trial)

theorem exactSolve_optimal {ids : List ι} (hn : ids.Nodup) (all : ∀ i, i ∈ ids) :
    X.Optimal (X.exactSolve ids) := by
  constructor
  · apply X.best_valid
    intro a ha
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp ha
    exact (X.trial_spec ((List.mem_sublists.mp hxs).nodup hn)).1
  · intro s hs
    let xs := ids.filter (fun i => decide (i ∈ s))
    have sub : xs.Sublist ids := List.filter_sublist
    have eq : xs.toFinset = s := by ext i; simp [xs,all i]
    have ht := (X.trial_spec (sub.nodup hn)).2 (by rwa [eq])
    rw [eq] at ht
    rw [← ht]
    exact X.le_best (List.mem_map.mpr ⟨xs,List.mem_sublists.mpr sub,rfl⟩)

omit [DecidableEq ι] in
theorem optimum_exists [Fintype ι] : ∃ a : Answer ι, X.Optimal a := by
  classical
  exact ⟨_,X.exactSolve_optimal (Finset.nodup_toList Finset.univ) (by simp)⟩

end Instance
end SAP
