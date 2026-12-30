/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGraph

@[expose] public section

/-! Consistency of arcs and placements on nonfailing paths. -/
namespace SAP.Cells.Graph
open Game Planner Trace Finset Fixed.Config

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ}
    (C : Fixed.Config I m k) (G : Graph ι σ E k) [Fintype ι] [DecidableEq ι]

def ok (w : W ι E k) := C.ok w.2 ∧ ∃ v, Prefix C G C.T.ids v w

theorem failed (xs : List ι) (h : W ι E k) (v : ℚ) (hv : v ≤ C.U)
    (T : Fin k × ι → ℚ) (K : Fin k × ι → ℕ) :
    Valid C.η C.n 0 C.U (ok C G) T K (tree C G xs none h v) := by
  induction xs generalizing v with
  | nil =>
    apply Valid.leaf
    left
    change v + -C.U ≤ 0
    linarith
  | cons i xs ih =>
    rw [tree,stages,List.map_cons,game,stage]
    apply valid_fixed
    exact ih _ (by simpa)

theorem still_valid (xs done : List ι) (h : History ι k) (v : ℚ) (as : List (Arrival (Fin k)))
    (q : RecordState.State C.n m k) (u : σ) (es : List E)
    (hv : v + xs.length*C.P ≤ C.U)
    (hq : q.val = record C.d as)
    (ho : Ordered m as) (hc : checked C.d C.η C.n as) (hg : C.legal h)
    (ht : ∀ i ∈ xs, atMost (C.T.first i) as)
    (hs : xs.Pairwise (fun i j => C.T.first i ≤ C.T.first j))
    (hf : ∀ i ∈ xs, i ∉ h.map Prod.fst) (hn : xs.Nodup)
    (hp : Prefix C G done u (es,h)) (hr : Recorded C q.val h)
    (hids : xs.reverse ++ done = C.T.ids) :
    Valid C.η C.n 0 C.U (ok C G) (C.lives h) (C.counters as)
      (tree C G xs (some (u,q)) (es,h) v) := by
  induction xs generalizing h v as q u es done with
  | nil =>
    apply Valid.leaf
    right
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hv
    simp only [List.reverse_nil,List.nil_append] at hids
    subst done
    refine ⟨by simpa [terminal] using hv,?_,fun ht' => ⟨⟨hg,ht'⟩,u,hp⟩⟩
    exact fun j => checked_safe ho C.padded_slots hc C.upper (by positivity) j.1 (C.T.first j.2)
  | cons i xs ih =>
    obtain ⟨hstart,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hn',hn⟩ := List.nodup_cons.mp hn
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hv
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at hids
    rw [tree,stages,List.map_cons,game,stage]
    apply valid_options
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · apply valid_fixed
      apply failed
      linarith [C.price,mul_nonneg (Nat.cast_nonneg (α := ℚ) xs.length) C.price]
    obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨he,hclear⟩ := List.mem_filter.mp he
    have hfree := (clear_iff C G hr e).mp hclear
    have hcost := G.nonneg e
    rcases List.mem_cons.mp ha with rfl|ha
    · apply valid_fixed
      exact ih (i::done) h _ as q (G.dst e) (e::es) (by linarith [C.price]) hq ho hc hg
        (fun j hj => ht j (List.mem_cons_of_mem _ hj)) hs
        (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hn (.skip hp he hfree) hr hids
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp ha
    have hal := (List.mem_filter.mp hc').2
    simp only [Bool.and_eq_true] at hal
    have hpay : I.profit i ≤ C.P := by have hx := hal.2; simp [Fixed.Config.allowed] at hx; exact hx.2.1
    have hv' : (v+(I.profit i-G.loss e)) + xs.length*C.P ≤ C.U := by linarith
    have ht' := ht i List.mem_cons_self
    apply valid_task (C.z_nonneg i c)
    intro b _
    let a := C.arrival i c b
    change Valid C.η C.n 0 C.U (ok C G) (C.lives ((i,c)::h))
      (fun j => if j ∈ active (I := I) i c then C.counters as j + Coin.tokens (C.z i c) b
        else C.counters as j)
      (tree C G xs (takeNext C G q.val e i c b) (e::es,(i,c)::h) (v+(I.profit i-G.loss e)))
    rw [← C.counters_cons,takeNext,next,hq]
    change Valid _ _ _ _ _ _ _ (tree C G xs
      ((C.admit (record C.d (a::as))).map (fun r => (G.dst e,r))) _ _)
    cases hq' : C.admit (record C.d (a::as)) with
    | none =>
      apply failed
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) xs.length) C.price]
    | some r =>
      have ho' : Ordered m (a::as) := .cons ho ht' (C.T.length i) (C.T.ends i)
      obtain ⟨hr',htest⟩ := (C.admit_spec (a := a) ht' ho (C.T.length i)
        (C.T.ends i)).2 r hq'
      apply ih (i::done) _ _ _ r (G.dst e) (e::es) hv' hr' ho' ⟨hc,htest⟩ _ _ hs _ hn
        (.take hp he hfree hal.1) _ hids
      · refine ⟨List.nodup_cons.mpr ⟨hf i List.mem_cons_self,hg.1⟩,?_⟩
        intro p hmem
        rcases List.mem_cons.mp hmem with rfl|hmem
        · exact hal.2
        · exact hg.2 p hmem
      · exact fun j hj => (head_time (a := a) ht').trans (hstart j hj)
      · intro j hj
        rw [List.map_cons,List.mem_cons]
        exact fun hh => hh.elim (fun h => hn' ((show j = i from h) ▸ hj))
          (hf j (List.mem_cons_of_mem _ hj))
      · rw [hr']
        have hrec := record_step C hr i c b
        rw [hq] at hrec
        exact hrec

theorem valid :
    Valid C.η C.n 0 C.U (ok C G) (fun _ => 0) (fun _ => 0)
      (tree C G C.T.ids.reverse (startState C G) ([],[]) 0) := by
  refine still_valid C G C.T.ids.reverse [] [] 0 []
    ⟨fun _ => RecordState.empty,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩ G.start []
    (by simp [U]) rfl .nil trivial ?_ ?_ ?_ ?_ ?_ .beginPath ?_ (by simp)
  · simp [legal]
  · simp [atMost]
  · simpa only [List.pairwise_reverse] using C.T.sorted
  · simp
  · simpa using C.T.nodup
  · simp [Recorded,RecordState.empty]

end SAP.Cells.Graph
