/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTape

@[expose] public section

/-!
# Optimizing extensions between two committed edges

The table for one height interval and one terminal edge stores
at most one path per first edge. Its size does not grow with the
number of ways to realize the extension.
-/
namespace SAP.Quantitative.Trim.Tape

variable {E : Type} [DecidableEq E] (D : Tape E) (z : ℚ) (b : Option E)

def choices (xs : List (List E)) (a : Option E) :=
  xs.filter (fun es => decide (state b es = a))

def raw (xs : List (List E)) := [] :: (D.edges.filter (fun e => decide (D.limit e ≤ z))).flatMap
  (fun e => (xs.filter fun es => D.next e (state b es)).map (e :: ·))

def table : ℕ → List (List E)
  | 0 => [[]]
  | k+1 =>
    let ys := D.raw z b (table k)
    D.ends.filterMap (fun a => (choices b ys a).argmax D.pay)

theorem table_size (k : ℕ) : (D.table z b (k+1)).length ≤ D.edges.length + 1 := by
  rw [table]
  exact (List.length_filterMap_le _ _).trans (by simp [ends])

variable {D z b} {xs : List (List E)} {k : ℕ} {a : Option E} {es : List E}

omit [DecidableEq E] in
theorem mem_raw : es ∈ D.raw z b xs ↔ es = [] ∨
    ∃ e ∈ D.edges, D.limit e ≤ z ∧ ∃ ys ∈ xs, D.next e (state b ys) ∧ e::ys = es := by
  simp [raw,and_assoc]

theorem table_spec (h : es ∈ D.table z b k) :
    D.Walk (state b es) b es ∧ D.allows z es := by
  induction k generalizing es with
  | zero =>
    simp [table] at h
    subst es
    exact ⟨.endAt _,by simp [allows]⟩
  | succ k ih =>
    rw [table] at h
    obtain ⟨a,_,hh⟩ := List.mem_filterMap.mp h
    have hx := (List.mem_filter.mp (List.argmax_mem hh)).1
    rcases mem_raw.mp hx with rfl | ⟨e,he,hz,ys,hy,hn,rfl⟩
    · exact ⟨.endAt _,by simp [allows]⟩
    obtain ⟨hw,hg⟩ := ih hy
    refine ⟨.take he hn hw,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hz
    · exact hg _ hi

theorem retain (ha : a ∈ D.ends) (h : es ∈ D.raw z b (D.table z b k))
    (he : state b es = a) :
    ∃ ys ∈ D.table z b (k+1), state b ys = a ∧ D.pay es ≤ D.pay ys := by
  let xs := choices b (D.raw z b (D.table z b k)) a
  have hm : es ∈ xs := List.mem_filter.mpr ⟨h,decide_eq_true he⟩
  cases hh : xs.argmax D.pay with
  | none => exact (List.ne_nil_of_mem hm (List.argmax_eq_none.mp hh)).elim
  | some ys =>
    rw [table]
    exact ⟨ys,List.mem_filterMap.mpr ⟨a,ha,hh⟩,
      of_decide_eq_true (List.mem_filter.mp (List.argmax_mem hh)).2,List.le_of_mem_argmax hm hh⟩

theorem table_bound (hb : b ∈ D.ends) (h : D.Walk a b es)
    (hz : D.allows z es) (hk : es.length ≤ k) :
    ∃ ys ∈ D.table z b k, state b ys = a ∧ D.pay es ≤ D.pay ys := by
  induction k generalizing a es with
  | zero =>
    have he : es = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    subst es
    exact ⟨[],by simp [table],h.state_eq,le_rfl⟩
  | succ k ih =>
    have ha := h.first hb
    cases h with
    | endAt => exact retain ha (mem_raw.mpr (Or.inl rfl)) rfl
    | @take e a b xs he hn hh =>
      obtain ⟨ys,hy,heq,hg⟩ := ih hh (fun i hi => hz _ (List.mem_cons_of_mem _ hi))
        (Nat.le_of_succ_le_succ hk)
      obtain ⟨ws,hw,ha',hp⟩ := retain ha (k := k) (b := b) (z := z) (es := e::ys)
        (mem_raw.mpr (Or.inr ⟨e,he,hz _ List.mem_cons_self,ys,hy,by rw [heq]; exact hn,rfl⟩)) rfl
      refine ⟨ws,hw,ha',le_trans ?_ hp⟩
      simp only [pay,List.map_cons,List.sum_cons] at hg ⊢
      exact add_le_add_right hg _

end SAP.Quantitative.Trim.Tape
