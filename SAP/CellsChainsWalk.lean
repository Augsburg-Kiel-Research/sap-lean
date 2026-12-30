/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsChains

@[expose] public section

/-! Exact correspondence between paths and sequences of ordinary
edges interspersed with complete table rows, in chronological order. -/
namespace SAP.Cells.Chains

variable {ι σ E : Type} {m k q r : ℕ} (P : SlotGraph ι σ E m k q)
    (keep : E → Bool) (R : Fin r → Row σ E)

inductive Decomp : σ → List E → List (Fin r) → Prop
  | nil {s} : P.accepts s → Decomp s [] []
  | solo {s e es js} : e ∈ P.edges (P.time e) s → keep e →
      Decomp (P.dst e) es js → Decomp s (e::es) js
  | row {s j es js} : (R j).enter = s → (R j).steps ≠ [] →
      Decomp (P.finish s (R j).steps) es js →
      Decomp s ((R j).steps ++ es) (j::js)

theorem Decomp.chain {s es js} (hd : Decomp P keep R s es js)
    (valid : ∀ j ∈ js, P.walk (R j).enter (R j).steps) : P.Chain s es := by
  induction hd with
  | nil h => exact (P.chain_nil _).mpr h
  | solo he _ _ ih => exact (P.chain_cons _ _ _).mpr ⟨he,ih valid⟩
  | row he _ _ ih =>
    subst he
    exact (P.chain_append _ _ _).mpr ⟨valid _ List.mem_cons_self,
      ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))⟩

variable [DecidableEq σ] [DecidableEq E]

theorem ordinary {s : σ} {e : E} (he : e ∈ P.edges (P.time e) s) (hk : keep e)
    (as : List (Ticket E r)) :
    (graph P keep R).Chain (Sum.inl s) (issue e::as) ↔
      (graph P keep R).Chain (Sum.inl (P.dst e)) as := by
  have hh : issue e ∈ choices P keep R (P.time e) (Sum.inl s) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,hk⟩,rfl⟩)
  erw [chain_cons,and_iff_right hh]
  simp [issue,next]

theorem row_chain {s : σ} {j : Fin r} (he : (R j).enter = s) (hne : (R j).steps ≠ [])
    (as : List (Ticket E r)) :
    (graph P keep R).Chain (Sum.inl s) (emit (R j).steps (some j) ++ as) ↔
      (graph P keep R).Chain (Sum.inl (P.finish s (R j).steps)) as := by
  have hh := mem_pool R j
  cases h : (R j).steps with
  | nil => contradiction
  | cons e es =>
    rw [h] at hh
    have hc : (e,es,some j) ∈ choices P keep R (P.time e) (Sum.inl s) := by
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨j,List.mem_finRange _,
        by simp [initial,he,h,emit]⟩)
    rw [emit,List.cons_append,chain_cons,and_iff_right hc,suffix _ _ _ e es (mem_tail R _ _ hh)]
    simp [SlotGraph.finish]

theorem encode {s es js} (h : Decomp P keep R s es js) :
    ∃ ys, (graph P keep R).Chain (Sum.inl s) ys ∧ original ys = es ∧ chosen ys = js := by
  induction h with
  | nil h => exact ⟨[],(SlotGraph.chain_nil _ _).mpr h,rfl,rfl⟩
  | @solo s e es js he hk _ ih =>
    obtain ⟨ys,hy,rfl,rfl⟩ := ih
    exact ⟨issue e::ys,(ordinary P keep R he hk _).mpr hy,rfl,rfl⟩
  | @row s j es js he hn _ ih =>
    obtain ⟨ys,hy,rfl,rfl⟩ := ih
    refine ⟨emit (R j).steps (some j) ++ ys,(row_chain P keep R he hn _).mpr hy,?_,?_⟩
    · exact (List.map_append).trans (congrArg (· ++ original ys) (original_emit _ _))
    · exact (List.filterMap_append).trans (congrArg (· ++ chosen ys) (chosen_emit _ _ hn))

theorem decode {s : σ} (as : List (Ticket E r))
    (h : (graph P keep R).Chain (Sum.inl s) as) :
    Decomp P keep R s (original as) (chosen as) := by
  cases hae : as with
  | nil => rw [hae] at h; exact Decomp.nil ((SlotGraph.chain_nil _ _).mp h)
  | cons a as =>
    rw [hae] at h
    have hh := (chain_cons P keep R _ _ _).mp h
    rcases List.mem_append.mp hh.1 with h₁ | h₂
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h₁
      obtain ⟨hm,hk⟩ := List.mem_filter.mp he
      exact Decomp.solo hm hk
        (decode as ((ordinary P keep R hm hk _).mp h))
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp h₂
      by_cases he : s = (R j).enter
      · cases hstep : (R j).steps with
        | nil => simp [initial,he,hstep,emit] at hj
        | cons e es =>
          rw [initial,ite_eq_left he,hstep,emit,List.head?_cons,Option.some.injEq] at hj
          subst a
          have ht := mem_pool R j
          rw [hstep] at ht
          obtain ⟨ys,rfl,hy⟩ := (suffix P keep R e es (mem_tail R _ _ ht) _).mp hh.2
          have hi := decode ys hy
          have hb : (R j).steps ≠ [] := by simp [hstep]
          have hc : Decomp P keep R s ((R j).steps ++ original ys) (j::chosen ys) := by
            apply Decomp.row he.symm hb
            rw [hstep,SlotGraph.finish]
            exact hi
          rw [show (e,es,some j)::(emit es none ++ ys) = emit (R j).steps (some j) ++ ys by
            rw [hstep]; rfl]
          rw [show original (emit (R j).steps (some j) ++ ys) =
              (R j).steps ++ original ys from List.map_append.trans
                (congrArg (· ++ original ys) (original_emit _ _)),
            show chosen (emit (R j).steps (some j) ++ ys) = j::chosen ys from
              List.filterMap_append.trans (congrArg (· ++ chosen ys) (chosen_emit _ _ hb))]
          exact hc
      · simp [initial,he] at hj
termination_by as.length
decreasing_by all_goals simp [hae]

end SAP.Cells.Chains
