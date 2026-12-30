/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeJourney

@[expose] public section

/-!
# Time paths of flush placements

The search uses feasible tiles with at most two labels per tile.
Only the comparison path must split at every input event.
-/
namespace SAP.Quantitative.Trim.Time
open Finset Tile Rows
variable {ι : Type} [LinearOrder ι] (X : Instance ι)

abbrev State (ι : Type) := ℚ × Finset (ι × ℚ)

def node (a : Answer ι) (t : ℚ) : State ι := (t,front X a t)

def course : Map (Tile ι) (State ι) :=
  ⟨fun t => node X t.a t.l,fun t => node X t.a t.r⟩

def toll (es : List (Tile ι)) := (es.map (pay X)).sum

def meets (i : ι) (e : Tile ι) := X.start i < e.r ∧ e.l < X.stop i

instance (i : ι) (e : Tile ι) : Decidable (meets X i e) := by unfold meets; infer_instance

def lo (e : Tile ι) :=
  (insert 0 ((e.a.tasks.filter (fun i => e.a.addr i = 0)).image X.height)).max' (insert_nonempty _ _)

def hi (e : Tile ι) :=
  (insert X.capacity ((e.a.tasks.filter (fun i => e.a.addr i ≠ 0)).image e.a.addr)).min'
    (insert_nonempty _ _)

def openAt (z : ℚ) (e : Tile ι) := lo X e ≤ z ∧ z ≤ hi X e

instance (z : ℚ) (e : Tile ι) : Decidable (openAt X z e) := by unfold openAt; infer_instance

variable [Fintype ι]

scoped instance : DecidableEq (Tile ι) := fun a b => decidable_of_iff
    (a.l = b.l ∧ a.r = b.r ∧ a.a.tasks = b.a.tasks ∧ a.a.addr = b.a.addr) (by
      rcases a with ⟨l,r,⟨s,u⟩⟩
      rcases b with ⟨l',r',⟨s',v⟩⟩
      simp)

def edges (all : Finset ι) :=
  (menu X 2 (fun _ _ => id)).filter (fun t => decide (Disjoint all t.a.tasks))

def states (all : Finset ι) :=
  ((edges X all).map (course X).src) ++ ((edges X all).map (course X).dst)

def interval (a : Answer ι) (l r : ℚ) : Tile ι := ⟨l,r,segment X a l r⟩

def Gap (l r : ℚ) := l < r ∧ ∀ z ∈ ends X, l < z → r ≤ z

variable {X} {a : Answer ι} {all : Finset ι} {t : Tile ι} {l r : ℚ}

theorem mem_edges (ht : t ∈ edges X all) : Sound X t ∧ Disjoint all t.a.tasks := by
  obtain ⟨hm,h⟩ := List.mem_filter.mp ht
  exact ⟨menu_sound _ _ _ _ hm,of_decide_eq_true h⟩

omit [Fintype ι] in
theorem align (ha : Flush X a) (h : l < r) (z : ℚ) (hz : z = l ∨ z = r) :
    node X (segment X a l r) z = node X a z := by
  refine Prod.ext rfl ?_
  change front X _ _ = front X _ _
  ext ⟨i,p⟩
  rw [mem_front,mem_front]
  constructor
  · rintro ⟨hi,h₁,h₂,he⟩
    exact ⟨(mem_filter.mp hi).1,h₁,h₂,(segment_addr ha hi).symm.trans he⟩
  · rintro ⟨hi,h₁,h₂,he⟩
    have hh : i ∈ (segment X a l r).tasks := mem_filter.mpr ⟨hi,by
      rcases hz with rfl|rfl <;> constructor <;> linarith⟩
    exact ⟨hh,h₁,h₂,(segment_addr ha hh).trans he⟩

omit [Fintype ι] in
theorem interval_pay (X : Instance ι) (a : Answer ι) (l r : ℚ) :
    pay X (interval X a l r) = X.value (born X a.tasks l r) := by
  suffices hh : Tile.tail X (interval X a l r).a.tasks l = born X a.tasks l r from congrArg X.value hh
  ext i
  simp only [Tile.tail,interval,segment,rows,crossing,born,mem_filter]
  constructor
  · rintro ⟨⟨hi,hr,_⟩,hl⟩; exact ⟨hi,hl,hr⟩
  · rintro ⟨hi,hl,hr⟩; exact ⟨⟨hi,hr,hl.trans_lt (X.valid i)⟩,hl⟩

theorem interval_mem (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (h : Gap X l r) :
    interval X a l r ∈ edges X all := by
  have hh : (crossing X a.tasks l r).card ≤ 2 := run_size ha
    (fun z hz => h.2 z (events_sub _ _ hz))
  have hs : Sound X (interval X a l r) :=
    ⟨h.1,(segment_flush ha).valid,fun _ hi => (mem_filter.mp hi).2⟩
  exact List.mem_filter.mpr ⟨menu_mem (fun _ _ => id) hl hr hh hs,
    decide_eq_true (hd.mono_right (filter_subset _ _))⟩

end SAP.Quantitative.Trim.Time
