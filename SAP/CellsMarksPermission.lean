/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMarksPath

@[expose] public section

/-! A selected cell task reaches a mark and is protected from every
overlapping mark. Conversely, an early announcement schedule allows
every task passing these two tests. -/
namespace SAP.Cells.Marks

variable {ι J : Type} {I : Instance ι} {m k : ℕ} {T : Schedule I m}
    (P : Marks T J k)

def remaining (s : Option J) (es : List (Arc ι J)) := s.toList ++ selected es

theorem ignore {i j : ι} {c : Fin k} {a : Arc ι J} {s : Option J} {es : List (Arc ι J)}
    (ha : a ∈ P.network.edges i s) (hij : T.first i ≤ T.first j) :
    P.offered (remaining s (a::es)) j c ↔ P.offered (remaining (after a) es) j c := by
  obtain ⟨_,hs,h⟩ := P.choice.mp ha
  cases ht : a.add with
  | none => simp [remaining,selected,after,hs,ht]
  | some t =>
    have hv (l : J) (hl : l ∈ s) : ¬P.hits j l :=
      fun hm => (not_lt_of_ge (hij.trans hm.1)) ((h t ht).1 _ hl)
    have mem (l : J) (hm : P.hits j l) :
        l ∈ remaining s (a::es) ↔ l ∈ remaining (after a) es := by
      have hn : s ≠ some l := fun hl => hv _ hl hm
      simp [remaining,selected,after,ht,hn]
    unfold offered
    exact and_congr_right fun _ => ⟨
      fun ⟨⟨l,hl,hm⟩,hf⟩ => ⟨⟨l,(mem l hm).mp hl,hm⟩, fun t ht hm => hf t ((mem t hm).mpr ht) hm⟩,
      fun ⟨⟨l,hl,hm⟩,hf⟩ => ⟨⟨l,(mem l hm).mpr hl,hm⟩, fun t ht hm => hf t ((mem t hm).mp ht) hm⟩⟩

theorem allow_iff {a : Arc ι J} {c : Fin k} :
    P.network.allowed a c = true ↔ P.permit a.task = true ∧
      ∃ j ∈ after a, P.hits a.task j ∧ P.openAt j c := by
  change P.allow a c = true ↔ _
  unfold allow
  cases after a <;> simp

theorem limit_iff {i : ι} {c : Fin k} {es : List (Arc ι J)}
    (h : ∀ j ∈ selected es, T.first i ≤ P.first j) :
    (∀ e ∈ es, T.last i < P.network.limit e c) ↔
    ∀ j ∈ selected es, P.hits i j → P.openAt j c = true := by
  constructor
  · intro hl j hj hm
    obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hj
    have hu : T.last i < P.limit a c := hl a ha
    simp only [limit,he] at hu
    split at hu
    · assumption
    · exact (not_lt_of_ge hm.2 hu).elim
  · intro hf e he
    change T.last i < P.limit e c
    rw [limit]
    cases ha : e.add with
    | none => exact T.ends i
    | some j =>
      change T.last i < if P.openAt j c then m else P.first j
      split
      · exact T.ends i
      · rename_i hn
        have hj : j ∈ selected es := List.mem_filterMap.mpr ⟨e,he,ha⟩
        exact lt_of_not_ge fun hji => hn (hf _ hj ⟨(h _ hj).trans (P.length _),hji⟩)

theorem at_head {a : Arc ι J} {c : Fin k} {xs : List ι} {es : List (Arc ι J)}
    (hr : P.network.Route xs (after a) es)
    (ht : ∀ i ∈ xs, T.first a.task ≤ T.first i) :
    let localTest := P.network.allowed a c ∧ ∀ e ∈ es, T.last a.task < P.network.limit e c
    let allTest := P.offered (remaining (after a) es) a.task c
    (localTest → allTest) ∧ (P.eager (a::es) → allTest → localTest) := by
  have he (j : J) : j ∈ remaining (after a) es ↔ j ∈ after a ∨ j ∈ selected es := by
    simp [remaining]
  have hl := P.limit_iff (c := c) (P.pending hr ht)
  constructor
  · rintro ⟨ha,hf⟩
    obtain ⟨hp,j,hj,hm,ho⟩ := P.allow_iff.mp ha
    refine ⟨hp,⟨j,(he _).mpr (.inl hj),hm⟩,?_⟩
    intro l h hml
    rcases (he _).mp h with h|h
    · have h' : j = l := Option.some.inj (hj.symm.trans h)
      exact h' ▸ ho
    · exact hl.mp hf _ h hml
  · rintro eager ⟨hp,⟨j,hj,hm⟩,hf⟩
    refine ⟨P.allow_iff.mpr ⟨hp,?_⟩,hl.mpr fun l h => hf l ((he _).mpr (.inr h))⟩
    rcases (he _).mp hj with h|h
    · exact ⟨j,h,hm,hf _ hj hm⟩
    · obtain ⟨t,ht,hu⟩ := eager.1 j h
      have hm' : P.hits a.task t :=
        ⟨hu, (P.length t).trans ((P.later hr t ht _ h).le.trans hm.2)⟩
      exact ⟨t,ht,hm',hf t ((he _).mpr (.inl ht)) hm'⟩

variable [DecidableEq ι]

theorem permission {i : ι} {c : Fin k} {s : Option J} {xs : List ι} {es : List (Arc ι J)}
    (hr : P.network.Route xs s es) (hs : xs.Pairwise (fun i j => T.first i ≤ T.first j))
    (hi : i ∈ xs) :
    let localTest := P.network.permitted T i c xs es = true
    let allTest := P.offered (remaining s es) i c
    (localTest → allTest) ∧ (P.eager es → allTest → localTest) := by
  induction xs generalizing s es with
  | nil => contradiction
  | cons j xs ih =>
    cases es with
    | nil => contradiction
    | cons a es =>
      obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
      dsimp only
      by_cases h : i = j
      · subst j
        rw [P.ignore hr.1 le_rfl,P.network.permitted_head]
        have he := (P.choice.mp hr.1).1
        have hh := P.at_head (a := a) (c := c) hr.2 (by rw [he]; exact ht)
        simpa only [he] using hh
      · have hi' := (List.mem_cons.mp hi).resolve_left h
        rw [P.ignore hr.1 (ht i hi'),Network.permitted,ite_eq_right h]
        have he := ih hr.2 hs hi'
        exact ⟨he.1,fun e => he.2 e.2⟩

end SAP.Cells.Marks
