/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabMemo

@[expose] public section

/-!
# Scheduling the guarded intervals

The prefix table is indexed by the possible left endpoints of
guards. The empty schedule retains the full path profit.
-/
namespace SAP.Quantitative.Trim.Narrow
open Finset SAP.Quantitative.Trim.Matrix
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]

structure Plan (ι σ W : Type) where
  D : Survey σ W
  X : Instance ι
  test : Test ι σ
  roof : ℚ
  floor : ℚ
  V : Finset ℚ

namespace Plan
variable (P : Plan ι σ W)

def names := (univ.sort (· ≤ ·) : List ι) ×ˢ P.V.sort (· ≤ ·)
def cuts := P.names.map fun t => t.2 - P.X.height t.1

def eligible (r : ℚ) (t : ι × ℚ) :=
  decide (P.floor ≤ t.2 - P.X.height t.1 ∧ t.2 ≤ r ∧ t.2 - P.X.height t.1 < P.roof)

def add (prev : ℚ → Matrix ι σ W) (r : ℚ) (t : ι × ℚ) :=
  merge P.D P.X (prev (t.2-P.X.height t.1)) (unit P.D P.X P.test P.roof t.1 t.2 r)

def step (prev : ℚ → Matrix ι σ W) (r : ℚ) :=
  Matrix.best P.D P.X (gap P.D P.floor r ::
    (P.names.filter (P.eligible r)).map (P.add prev r))

def table : ℕ → ℚ → Matrix ι σ W
  | 0 => fun r => gap P.D P.floor r
  | k+1 =>
    let prev := memo P.cuts (table k)
    P.step prev

variable {P} {k : ℕ} {r : ℚ}

omit [DecidableEq σ] in
theorem mem_names {t : ι × ℚ} : t ∈ P.names ↔ t.2 ∈ P.V := by cases t; simp [names,List.mem_product]

theorem unfold_table :
    P.table (k+1) r =
      Matrix.best P.D P.X (gap P.D P.floor r ::
        (P.names.filter (P.eligible r)).map (P.add (P.table k) r)) := by
  rw [table,step]
  congr 2
  apply List.map_congr_left
  intro t ht
  have he : t.2 - P.X.height t.1 ∈ P.cuts :=
    List.mem_map.mpr ⟨_,(List.mem_filter.mp ht).1,rfl⟩
  rw [add,add,memo_eq he]

theorem sound (P : Plan ι σ W) (k : ℕ) (r : ℚ) :
    Sound P.D P.X P.test P.roof P.floor r (P.table k r) := by
  induction k generalizing r with
  | zero => exact sound_gap
  | succ k ih =>
    rw [unfold_table]
    apply sound_best
    intro M hM
    rcases List.mem_cons.mp hM with rfl|hm
    · exact sound_gap
    obtain ⟨⟨i,v⟩,ht,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl,hr,hu⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
    exact (ih _).merge (unit_sound hr) hl
      ((sub_le_self v (P.X.pos i).le).trans hr) hu

variable {read : ℚ → σ}

theorem skip (P : Plan ι σ W) (k : ℕ) (r : ℚ) :
    Earn P.D P.X P.test P.floor r (P.table k r) read 0 := by
  cases k with
  | zero => exact earn_gap
  | succ k =>
    rw [unfold_table]
    exact earn_gap.best List.mem_cons_self

theorem take {i : ι} {v g : ℚ}
    (hm : v ∈ P.V) (hl : P.floor ≤ v - P.X.height i) (hr : v ≤ r) (hu : r ≤ P.roof)
    (h₁ : P.test i (v-P.X.height i) (read (v-P.X.height i))) (h₂ : P.test i v (read v))
    (hf : r < P.roof → ¬ P.test i r (read r))
    (he : Earn P.D P.X P.test P.floor (v-P.X.height i) (P.table k (v-P.X.height i)) read g) :
    Earn P.D P.X P.test P.floor r (P.table (k+1) r) read (g + P.X.profit i) := by
  have hh := (sub_lt_self v (P.X.pos i)).trans_le hr
  have ht := hh.trans_le hu
  have hm' : (i,v) ∈ P.names.filter (P.eligible r) :=
    List.mem_filter.mpr ⟨mem_names.mpr hm,decide_eq_true ⟨hl,hr,ht⟩⟩
  rw [unfold_table]
  exact (Earn.merge (P.sound _ _) (unit_sound hr) he (unit_earn hr h₁ h₂ hf) hl hh.le ht).best
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(i,v),hm',rfl⟩))

end Plan
end SAP.Quantitative.Trim.Narrow
