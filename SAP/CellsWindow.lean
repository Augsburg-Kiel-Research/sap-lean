/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsWalk

@[expose] public section

/-!
# Restricting the joint solver to a subproblem

Identity arcs pad the time range. A task may only enter if every slot
of its lifetime belongs to the range. The construction also works for
a noncontiguous set of slots.
-/
namespace SAP.Cells.Window
open Quantitative.Path.Sweep

variable {ι σ E : Type} {X : Instance ι} {m k q : ℕ} (T : Schedule X m)
    (P : SlotGraph ι σ E m k q) (ts : List (Fin m))

def Inside (i : ι) := ∀ t : Fin m, Here T i t.val → t ∈ ts

instance (i : ι) : Decidable (Inside T ts i) := by unfold Inside; infer_instance

abbrev Arc (σ E : Type) (m : ℕ) := (Fin m × σ) ⊕ E

def graph : SlotGraph ι σ (Arc σ E m) m k q where
  start := P.start
  accepts := P.accepts
  vertices := P.vertices
  covered := P.covered
  edges t s := if t ∈ ts then (P.edges t s).map Sum.inr else [Sum.inl (t,s)]
  time := Sum.elim Prod.fst P.time
  timestamp t s e he := by
    split at he
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      exact P.timestamp _ _ _ hf
    · obtain rfl := List.mem_singleton.mp he
      rfl
  dst := Sum.elim Prod.snd P.dst
  allow i c := decide (Inside T ts i) && P.allow i c
  offer e c := Sum.elim (fun _ => true) (fun f => P.offer f c) e
  witness e j := Sum.elim (fun _ => false) (fun f => P.witness f j) e
  reward := Sum.elim (fun _ => 0) P.reward

def read (es : List (Arc σ E m)) := es.filterMap Sum.getRight?

theorem dates (h : ts.Sublist (List.finRange m)) :
    (List.finRange m).filter (fun t => decide (t ∈ ts)) = ts := by
  have hh := h.filter (fun t => decide (t ∈ ts))
  rw [List.filter_eq_self.mpr fun _ ht => decide_eq_true ht] at hh
  exact (hh.eq_of_length (le_antisymm hh.length_le
    ((List.filter_sublist.nodup (List.nodup_finRange _)).length_le_of_subset
      fun _ ht => of_decide_eq_true (List.mem_filter.mp ht).2))).symm

theorem decode {xs : List (Fin m)} {es : List (Arc σ E m)} {s : σ}
    (h : (graph T P ts).Route xs s es) :
    P.Route (xs.filter fun t => decide (t ∈ ts)) s (read es) := by
  induction xs generalizing es s with
  | nil => cases es <;> first | contradiction | exact h
  | cons t xs ih =>
    cases es with
    | nil => contradiction
    | cons a es =>
      have he := h.1
      by_cases ht : t ∈ ts
      · simp only [graph,ht,ite_true] at he
        obtain ⟨e,hf,rfl⟩ := List.mem_map.mp he
        rw [List.filter_cons,ite_eq_left (decide_eq_true ht)]
        exact ⟨hf,ih h.2⟩
      · simp only [graph,ht,ite_false,List.mem_singleton] at he
        subst a
        rw [List.filter_cons,ite_eq_right (by simp [ht])]
        exact ih (es := es) h.2

theorem encode {xs : List (Fin m)} {es : List E} {s : σ}
    (h : P.Route (xs.filter fun t => decide (t ∈ ts)) s es) :
    ∃ ys, (graph T P ts).Route xs s ys ∧ read ys = es := by
  induction xs generalizing es s with
  | nil => cases es <;> first | contradiction | exact ⟨[],h,rfl⟩
  | cons t xs ih =>
    by_cases ht : t ∈ ts
    · rw [List.filter_cons,ite_eq_left (decide_eq_true ht)] at h
      cases es with
      | nil => contradiction
      | cons e es =>
        obtain ⟨ys,hy,rfl⟩ := ih h.2
        refine ⟨Sum.inr e::ys,⟨?_,hy⟩,rfl⟩
        simp only [graph,ht,ite_true]
        exact List.mem_map.mpr ⟨e,h.1,rfl⟩
    · rw [List.filter_cons,ite_eq_right (by simp [ht])] at h
      obtain ⟨ys,hy,rfl⟩ := ih h
      exact ⟨Sum.inl (t,s)::ys,⟨by simp [graph,ht],hy⟩,rfl⟩

theorem permit (i : ι) (c : Fin k) (es : List (Arc σ E m)) :
    (graph T P ts).Permits T i c es ↔ Inside T ts i ∧ P.Permits T i c (read es) := by
  have hw (j : Fin q) : (∃ e ∈ es, (graph T P ts).witness e j ∧
      Here T i ((graph T P ts).time e).val) ↔
      ∃ e ∈ read es, P.witness e j ∧ Here T i (P.time e).val := by
    induction es with
    | nil => simp [read]
    | cons a es ih =>
      rw [List.exists_mem_cons_iff,ih]
      cases a with
      | inl v => exact or_iff_right (fun h => Bool.false_ne_true h.1)
      | inr e =>
        change _ ↔ ∃ f ∈ e::read es, P.witness f j ∧ Here T i (P.time f).val
        rw [List.exists_mem_cons_iff]
        rfl
  have ho : (∀ e ∈ es, Here T i ((graph T P ts).time e).val → (graph T P ts).offer e c) ↔
      ∀ e ∈ read es, Here T i (P.time e).val → P.offer e c := by
    clear hw
    induction es with
    | nil => simp [read]
    | cons a es ih =>
      rw [List.forall_mem_cons,ih]
      cases a with
      | inl v => exact and_iff_right (fun _ => rfl)
      | inr e =>
        change _ ↔ ∀ f ∈ e::read es, Here T i (P.time f).val → P.offer f c
        rw [List.forall_mem_cons]
        rfl
  unfold SlotGraph.Permits
  rw [ho,forall_congr' hw]
  simp [graph,and_assoc]

theorem pay (es : List (Arc σ E m)) : (graph T P ts).pay es = P.pay (read es) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    cases a <;> simp [SlotGraph.pay,graph,read] at ih ⊢ <;> exact ih

end SAP.Cells.Window
