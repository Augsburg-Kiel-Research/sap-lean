/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSlot

@[expose] public section

/-!
# Exact lifetime tests over slot paths

A successful assignment has a witnessing slot for each required bit.
The witnesses may occur at different times. Its cell must also be
offered at every slot of its lifetime.
-/
namespace SAP.Cells.SlotGraph
open Quantitative.Path.Slots Quantitative.Path.Sweep

variable {ι σ E : Type} {X : Instance ι} {m k q : ℕ}
    (T : Schedule X m) (P : SlotGraph ι σ E m k q)

def Permits (i : ι) (c : Fin k) (es : List E) :=
  P.allow i c ∧
  (∀ j, ∃ e ∈ es, P.witness e j ∧ Here T i (P.time e).val) ∧
  ∀ e ∈ es, Here T i (P.time e).val → P.offer e c

theorem before (i : ι) (c : Fin k) (e : E) (es : List E)
    (h : (P.time e).val < T.first i) :
    P.Permits T i c (e::es) ↔ P.Permits T i c es := by
  have hn : ¬Here T i (P.time e).val := fun a => h.not_ge a.1
  simp [Permits,hn]

theorem point_of_edge {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ}
    (h : P.diagram.Route xs s es) (e : E) (he : e ∈ read es) :
    point (P.time e) ∈ xs := by
  induction xs generalizing es s with
  | nil => cases es <;> contradiction
  | cons a xs ih =>
    apply List.mem_cons.mpr
    rcases Quantitative.Path.Slots.cases a with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · obtain ⟨ys,rfl,hr⟩ := P.arriving h
      exact Or.inr (ih hr he)
    · obtain ⟨f,hf,ys,rfl,hr⟩ := P.tick h
      change e ∈ f::read ys at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl (congrArg point (P.timestamp _ _ _ hf))
      · exact Or.inr (ih hr he)

theorem sees (i : ι) (j : Fin q) {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ}
    (h : P.diagram.Route xs s es) :
    Witness.sees (schedule T) P.flags (orig i) j xs es ↔
      ∃ e ∈ read es, P.witness e j ∧ (P.time e).val ≤ T.last i := by
  induction xs generalizing es s with
  | nil => cases es <;> first | contradiction | simp [Witness.sees,read]
  | cons a xs ih =>
    rcases Quantitative.Path.Slots.cases a with ⟨a,rfl⟩ | ⟨t,rfl⟩
    · obtain ⟨ys,rfl,hr⟩ := P.arriving h
      simpa [Witness.sees,read,flags] using ih hr
    · obtain ⟨e,he,ys,rfl,hr⟩ := P.tick h
      have hh := ih hr
      rw [Witness.sees,List.zip_cons_cons,List.exists_mem_cons_iff]
      change P.witness e j ∧ t.val ≤ T.last i ∨ Witness.sees (schedule T) P.flags (orig i)
        j xs ys ↔ ∃ f ∈ e::read ys, P.witness f j ∧ (P.time f).val ≤ T.last i
      rw [hh,List.exists_mem_cons_iff,P.timestamp _ _ _ he]

theorem reserves (i : ι) (c : Fin k) (es : List (Arc ι σ E)) :
    (∀ a ∈ es, (schedule T).last (orig i) < P.diagram.limit a c) ↔
      ∀ e ∈ read es, (P.time e).val ≤ T.last i → P.offer e c := by
  induction es with
  | nil => simp [read]
  | cons a es ih =>
    rw [List.forall_mem_cons,ih]
    cases a with
    | inl v => exact and_iff_right (T.ends i)
    | inr e =>
      change ((T.last i < if P.offer e c then m else (P.time e).val) ∧ _) ↔
        ∀ f ∈ e::read es, (P.time f).val ≤ T.last i → P.offer f c
      rw [List.forall_mem_cons]
      cases he : P.offer e c <;> simp [T.ends i]

variable [DecidableEq ι] [DecidableEq σ]

abbrev check := Witness.query (schedule T) P.flags k

theorem permission {i : ι} {c : Fin k} {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ}
    (h : P.diagram.Route xs s es) (hi : orig i ∈ xs)
    (ho : xs.Pairwise (fun i j => key T i ≤ key T j)) :
    (P.check T).permits (schedule T) P.diagram (orig i) c xs es = true ↔
      P.Permits T i c (read es) := by
  induction xs generalizing s es with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho
    by_cases hia : orig i = a
    · subst a
      obtain ⟨ys,rfl,hr⟩ := P.arriving h
      have hl (e : E) (he : e ∈ read ys) : T.first i ≤ (P.time e).val := by
        have hx := ha _ (P.point_of_edge hr e he)
        change 2*T.first i ≤ 2*(P.time e).val+1 at hx
        omega
      rw [Witness.permission _ _ _ h hi,Diagram.permitted_head,P.reserves T]
      have ht : Witness.suffix (orig i) (orig i::xs) (Sum.inl (i,s)::ys) =
          (orig i::xs).zip (Sum.inl (i,s)::ys) := by simp [Witness.suffix]
      rw [ht]
      change (P.allow i c ∧ _) ∧ (∀ j, Witness.sees (schedule T) P.flags (orig i) j
        (orig i::xs) (Sum.inl (i,s)::ys)) ↔ P.Permits T i c (read ys)
      simp_rw [P.sees T _ _ h]
      change (P.allow i c ∧ _) ∧ (∀ j, ∃ e ∈ read ys, P.witness e j ∧ (P.time e).val ≤
        T.last i) ↔ _
      unfold Permits Here
      constructor
      · rintro ⟨⟨hc,ho⟩,hw⟩
        exact ⟨hc,fun j => by
          obtain ⟨e,he,he',hh⟩ := hw j
          exact ⟨e,he,he',hl e he,hh⟩,fun e he hh => ho e he hh.2⟩
      · rintro ⟨hc,hw,ho⟩
        exact ⟨⟨hc,fun e he hh => ho e he ⟨hl e he,hh⟩⟩,fun j => by
          obtain ⟨e,he,he',hh⟩ := hw j
          exact ⟨e,he,he',hh.2⟩⟩
    · have hix := (List.mem_cons.mp hi).resolve_left hia
      rcases Quantitative.Path.Slots.cases a with ⟨a,rfl⟩ | ⟨t,rfl⟩
      · obtain ⟨ys,rfl,hr⟩ := P.arriving h
        rw [Reverse.tail _ _ _ hia]
        exact ih hr hix hb
      · obtain ⟨e,he,ys,rfl,hr⟩ := P.tick h
        have hx := ha _ hix
        change 2*t.val+1 ≤ 2*T.first i at hx
        have hh : (P.time e).val < T.first i := by rw [P.timestamp _ _ _ he]; omega
        rw [Reverse.tail _ _ _ hia,ih hr hix hb]
        exact (P.before T _ _ e _ hh).symm

theorem no_point {t : Fin m} {c : Fin k} {xs : List (Label ι m)}
    {es : List (Arc ι σ E)} {s : σ} (h : P.diagram.Route xs s es) (ht : point t ∈ xs) :
    ¬ (P.check T).permits (schedule T) P.diagram (point t) c xs es := by
  induction xs generalizing s es with
  | nil => contradiction
  | cons a xs ih =>
    by_cases hta : point t = a
    · subst a
      obtain ⟨e,he,ys,rfl,hr⟩ := P.tick h
      rw [Reverse.head _ _ _ hr]
      exact fun he => Bool.false_ne_true he.1.1
    · obtain ⟨a',_,ys,rfl,hr⟩ := P.diagram.advance h
      rw [Reverse.tail _ _ _ hta]
      exact ih hr ((List.mem_cons.mp ht).resolve_left hta)

end SAP.Cells.SlotGraph
