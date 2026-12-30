/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsLevelsBody

@[expose] public section

/-!
# Restriction of a comparison to a time range

Each level may use an arbitrary fractional assignment. A task's
claimed profit contribution at that level need only be bounded by
its fractional contribution. Higher claims avoid every ordinary slot
of a lower level, so splitting at such a slot preserves their sum.
-/
namespace SAP.Cells.Levels
open Finset Quantitative.Path.Sweep

variable {ι σ E : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (P : Sweep ι σ E m) (p : ℤ → ι → ℚ) (L : Level T E) (ls : List (Level T E))

def Avoid (es : List E) := ∀ U ∈ ls, ∀ i, Window.Inside T (es.map P.time) i →
    p U.number i ≠ 0 → ∀ e ∈ es, L.keep e → ¬ Here T i (P.time e).val

variable [Fintype ι]

inductive Against (η : ℚ) (es : List E) : List (Level T E) → Prop
  | nil : Against η es []
  | cons {l us} {x : ι → Fin l.k → ℚ} : Fractional X l.width η x →
      (∀ i, Window.Inside T (es.map P.time) i → p l.number i ≤ ∑ c, X.profit i * x i c) →
      (∀ i c, 0 < x i c → Window.Inside T (es.map P.time) i → l.Permits P i c es) →
      Avoid P p l us es → Against η es us → Against η es (l::us)

def amount (ts : List (Fin m)) := ∑ i, if Window.Inside T ts i then p L.number i else 0

def gain (ts : List (Fin m)) := (ls.map fun u => amount p u ts).sum

theorem gain_cons (ts : List (Fin m)) :
    gain p (L::ls) ts = amount p L ts + gain p ls ts := by simp [gain]

theorem gain_nil (ls : List (Level T E)) : gain p ls [] = 0 := by
  have hn (i : ι) : ¬ Window.Inside T [] i := fun hi =>
    List.not_mem_nil (hi ⟨T.first i,(T.length i).trans_lt (T.ends i)⟩ ⟨le_rfl,T.length i⟩)
  induction ls with
  | nil => simp [gain]
  | cons l us ih => simp [gain_cons,ih,amount,hn]

def onRange {k : ℕ} (T : Schedule X m) (ts : List (Fin m)) (x : ι → Fin k → ℚ)
    (i : ι) (c : Fin k) := if Window.Inside T ts i then x i c else 0

theorem onRange_spec {x : ι → Fin L.k → ℚ} {η : ℚ} (ts : List (Fin m))
    (hf : Fractional X L.width η x)
    (hp : ∀ i, Window.Inside T ts i → p L.number i ≤ ∑ c, X.profit i * x i c) :
    Fractional X L.width η (onRange T ts x) ∧ amount p L ts ≤ fractionalValue X (onRange T ts x) ∧
    ∀ i c, 0 < onRange T ts x i c → 0 < x i c ∧ Window.Inside T ts i := by
  have ha (i) (c) (h : 0 < onRange T ts x i c) : 0 < x i c ∧ Window.Inside T ts i := by
    unfold onRange at h
    split at h
    next hi => exact ⟨h,hi⟩
    next => contradiction
  have hd (i) (c) : onRange T ts x i c ≤ x i c := by
    unfold onRange; split
    · exact le_rfl
    · exact hf.nonneg _ _
  refine ⟨⟨hf.positive,?_,?_,fun i c hi => hf.small _ _ (ha _ _ hi).1,?_⟩,?_,ha⟩
  · intro i c
    exact ite_nonneg (hf.nonneg _ _) le_rfl
  · intro i
    exact (sum_le_sum (fun c _ => hd i c)).trans (hf.unit _)
  · intro c t
    refine le_trans ?_ (hf.load c t)
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hd i c) (by unfold demand; split; exact (X.pos _).le; exact le_rfl)
  · apply sum_le_sum
    intro i _
    by_cases hi : Window.Inside T ts i
    · simpa [onRange,hi] using hp _ hi
    · simp [onRange,hi]

variable {P p L ls} {xs ys : List E} {η : ℚ}

theorem Against.restrict (h : Against P p η ys ls) (hn : (ys.map P.time).Nodup)
    (hs : xs ⊆ ys) : Against P p η xs ls := by
  induction h with
  | nil => exact Against.nil
  | cons hf hp ha hv _ ih =>
    exact Against.cons hf (fun i hi => hp _ (contained hs hi))
      (fun i c hh hi => (ha i c hh (contained hs hi)).restrict hn hs hi)
      (fun u hu i hi hp e he => hv u hu i (contained hs hi) hp e (hs he)) ih

omit [Fintype ι] in
theorem Avoid.restrict (h : Avoid P p L ls ys) (hs : xs ⊆ ys) : Avoid P p L ls xs :=
  fun u hu i hi hp e he => h u hu i (contained hs hi) hp e (hs he)

omit [Fintype ι] in
theorem split_inside {ts us : List (Fin m)} {t : Fin m} {i : ι}
    (hs : (ts ++ t::us).Pairwise (· < ·)) (hi : Window.Inside T (ts ++ t::us) i)
    (hn : ¬ Here T i t.val) : Window.Inside T ts i ∨ Window.Inside T us i := by
  obtain ⟨_,hr,hl⟩ := List.pairwise_append.mp hs
  by_cases hb : T.last i < t.val
  · left
    intro u hu
    rcases List.mem_append.mp (hi u hu) with h|h
    · exact h
    rcases List.mem_cons.mp h with rfl|h
    · exact (hn hu).elim
    exact ((hu.2.trans_lt hb).not_ge ((List.pairwise_cons.mp hr).1 u h).le).elim
  · right
    have hh : t.val < T.first i := lt_of_not_ge (fun h => hn ⟨h,le_of_not_gt hb⟩)
    intro u hu
    rcases List.mem_append.mp (hi u hu) with h|h
    · exact ((hh.trans_le hu.1).not_ge (hl u h _ List.mem_cons_self).le).elim
    exact (List.mem_cons.mp h).resolve_left (fun h => hn (h ▸ hu))

theorem gain_split {e : E} (hk : L.keep e) (h : Avoid P p L ls (xs++e::ys))
    (ht : (xs++e::ys).map P.time <:+: List.finRange m) :
    gain p ls ((xs++e::ys).map P.time) = gain p ls (xs.map P.time) + gain p ls (ys.map P.time) := by
  have hs := (List.sortedLT_finRange m).pairwise.sublist ht.sublist
  have hn := ht.sublist.nodup (List.nodup_finRange _)
  rw [List.map_append,List.map_cons] at hs hn
  have hx (u : Level T E) (hu : u ∈ ls) :
      amount p u ((xs++e::ys).map P.time) =
        amount p u (xs.map P.time) + amount p u (ys.map P.time) := by
    unfold amount
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hp : p u.number i = 0
    · simp [hp]
    by_cases hi : Window.Inside T ((xs++e::ys).map P.time) i
    · have hnot := h u hu i hi hp _ (List.mem_append_right _ List.mem_cons_self) hk
      rw [ite_eq_left hi]
      rw [List.map_append,List.map_cons] at hi
      have hd (h₁ : Window.Inside T (xs.map P.time) i) (h₂ : Window.Inside T (ys.map P.time) i) :
          False := by
        let t : Fin m := ⟨T.first i,(T.length i).trans_lt (T.ends i)⟩
        have h₀ : Here T i t.val := ⟨le_rfl,T.length _⟩
        exact (List.nodup_append.mp hn).2.2 _ (h₁ _ h₀) _ (List.mem_cons_of_mem _ (h₂ _ h₀)) rfl
      rcases split_inside hs hi hnot with h₁|h₂
      · rw [ite_eq_left h₁,ite_eq_right (hd h₁),add_zero]
      · rw [ite_eq_right (fun h₁ => hd h₁ h₂),ite_eq_left h₂,zero_add]
    · have h₁ : ¬ Window.Inside T (xs.map P.time) i :=
        fun hx => hi (contained (fun _ hm => List.mem_append_left _ hm) hx)
      have h₂ : ¬ Window.Inside T (ys.map P.time) i :=
        fun hy => hi (contained (fun _ hm => List.mem_append_right _ (List.mem_cons_of_mem _ hm)) hy)
      rw [ite_eq_right hi,ite_eq_right h₁,ite_eq_right h₂,zero_add]
  unfold gain
  rw [List.map_congr_left hx]
  simp [List.sum_map_add]

end SAP.Cells.Levels
