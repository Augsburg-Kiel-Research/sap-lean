/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMarks

@[expose] public section

/-! Legal sequences of marks are exactly the ordered ones. A prescribed
sequence can be realized by announcing each mark at the earliest arrival
following the previous one. -/
namespace SAP.Cells.Marks
variable {ι J : Type} {I : Instance ι} {m k : ℕ} {T : Schedule I m}
    (P : Marks T J k)

theorem later {xs : List ι} {s : Option J} {es : List (Arc ι J)}
    (hr : P.network.Route xs s es) (l : J) (hl : l ∈ s) :
    ∀ j ∈ selected es, P.last l < P.first j := by
  induction xs generalizing s es l with
  | nil => cases es <;> first | contradiction | simp [selected]
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons a es =>
      obtain ⟨_,hv,ha⟩ := P.choice.mp hr.1
      change ∀ j ∈ (a::es).filterMap Arc.add, _
      rw [List.filterMap_cons]
      cases he : a.add with
      | none =>
        apply ih hr.2 l
        change l ∈ after a
        simp [after,he,hv,hl]
      | some t =>
        obtain ⟨h,_,ht⟩ := ha t he
        have hlt := (h l hl).trans_le ht
        have hmem : t ∈ after a := by simp [after,he]
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hlt
        · exact (hlt.trans_le (P.length t)).trans (ih hr.2 t hmem _ hj)

theorem ordered_of_route {xs : List ι} {s : Option J} {es : List (Arc ι J)}
    (hr : P.network.Route xs s es) : P.ordered (selected es) := by
  induction xs generalizing s es with
  | nil => cases es <;> first | contradiction | simp [selected,ordered]
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons a es =>
      obtain ⟨_,_,ha⟩ := P.choice.mp hr.1
      have h := ih hr.2
      unfold selected
      rw [List.filterMap_cons]
      cases he : a.add with
      | none => exact h
      | some t =>
        have hmem : t ∈ after a := by simp [after,he]
        refine ⟨?_,List.pairwise_cons.mpr ⟨P.later hr.2 t hmem,h.2⟩⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (ha _ he).2.1
        · exact h.1 _ hj

theorem pending {xs : List ι} {s : Option J} {es : List (Arc ι J)} {u : ℕ}
    (hr : P.network.Route xs s es) (hu : ∀ i ∈ xs, u ≤ T.first i) :
    ∀ j ∈ selected es, u ≤ P.first j := by
  intro j hj
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hj
  induction xs generalizing s es with
  | nil => cases es <;> contradiction
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons b es =>
      rcases List.mem_cons.mp ha with rfl|ha
      · exact (hu i List.mem_cons_self).trans (((P.choice.mp hr.1).2.2 _ he).2.2)
      · exact ih hr.2 (fun _ h => hu _ (List.mem_cons_of_mem _ h))
          (List.mem_filterMap.mpr ⟨_,ha,he⟩) ha

def eager : List (Arc ι J) → Prop
  | [] => True
  | a::es => (∀ j ∈ selected es, ∃ t ∈ after a, T.first a.task ≤ P.last t) ∧ eager es

def waiting (s : Option J) (xs : List ι) (js : List J) :=
  ∀ j ∈ js, P.label j ∈ xs ∧ ∀ l ∈ s, P.last l < P.first j

theorem announce (xs : List ι) (hs : xs.Pairwise (fun i j => T.first i ≤ T.first j))
    (s : Option J) (js : List J) (ho : P.ordered js) (hw : P.waiting s xs js) :
    ∃ es : List (Arc ι J), P.network.Route xs s es ∧ selected es = js ∧ P.eager es := by
  induction xs generalizing s js with
  | nil =>
    cases js with
    | nil => exact ⟨[],trivial,rfl,trivial⟩
    | cons j js => exact (List.not_mem_nil (hw j List.mem_cons_self).1).elim
  | cons i xs ih =>
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
    have remain (j : J) (hj : j ∈ js) (hl : T.first i < P.first j) : P.label j ∈ xs :=
      (List.mem_cons.mp (hw j hj).1).resolve_left (fun h => by
        unfold first at hl
        rw [h] at hl
        exact lt_irrefl _ hl)
    by_cases h : P.vacant s i ∧ js ≠ []
    · obtain ⟨hv,hne⟩ := h
      cases js with
      | nil => contradiction
      | cons j js =>
        have hi : T.first i ≤ P.first j := by
          unfold first
          rcases List.mem_cons.mp (hw j List.mem_cons_self).1 with e|e
          · rw [e]
          · exact ht _ e
        obtain ⟨hj,hord⟩ := List.pairwise_cons.mp ho.2
        have hw' : P.waiting (some j) xs js := by
          intro l hl
          refine ⟨remain _ (List.mem_cons_of_mem _ hl)
            ((hi.trans (P.length j)).trans_lt (hj l hl)),?_⟩
          simpa using hj l hl
        obtain ⟨es,hr,hsel,he⟩ := ih hs (some j) js
          ⟨fun _ h => ho.1 _ (List.mem_cons_of_mem _ h),hord⟩ hw'
        refine ⟨⟨i,s,some j⟩::es,⟨P.choice.mpr ⟨rfl,rfl,?_⟩,hr⟩,?_,?_,he⟩
        · intro l hl
          obtain rfl := Option.some.inj hl
          exact ⟨hv,ho.1 _ List.mem_cons_self,hi⟩
        · exact congrArg (List.cons j) hsel
        · exact fun _ _ => ⟨j,rfl,hi.trans (P.length _)⟩
    · have ha (j : J) (hj : j ∈ js) : ∃ l ∈ s, T.first i ≤ P.last l := by
        by_contra! hno
        exact h ⟨hno,fun he => List.not_mem_nil (he ▸ hj)⟩
      have hw' : P.waiting s xs js := by
        intro j hj
        obtain ⟨l,hl,hh⟩ := ha j hj
        exact ⟨remain _ hj (hh.trans_lt ((hw _ hj).2 l hl)),(hw _ hj).2⟩
      obtain ⟨es,hr,hsel,he⟩ := ih hs s js ho hw'
      refine ⟨⟨i,s,none⟩::es,⟨List.mem_cons_self,hr⟩,hsel,?_,he⟩
      exact fun j hj => ha j (hsel ▸ hj)

end SAP.Cells.Marks
