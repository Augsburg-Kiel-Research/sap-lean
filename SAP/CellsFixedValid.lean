/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsFixed

@[expose] public section

/-! A successful fixed-path play meets the true load tests or incurs
the overload penalty. Failed plays receive at most zero. -/

namespace SAP.Cells.Fixed.Config
open Game Planner Trace Finset

variable {ι : Type} {I : Instance ι} {m k : ℕ} (C : Config I m k)
    [Fintype ι] [DecidableEq ι]

theorem failed (xs : List ι) (h : History ι k) (v : ℚ) (hv : v ≤ C.U)
    (T : Fin k × ι → ℚ) (K : Fin k × ι → ℕ) :
    Valid C.η C.n 0 C.U C.ok T K (C.tree xs none h v) := by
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

def counters (as : List (Arrival (Fin k))) (j : Fin k × ι) :=
  live j.1 (C.T.first j.2) as

theorem counters_cons (as : List (Arrival (Fin k))) (i : ι) (c : Fin k) (b : Bool) :
    C.counters (C.arrival i c b::as) =
      fun j => if j ∈ active (I := I) i c then C.counters as j +
        Coin.tokens (C.z i c) b else C.counters as j := by
  funext j
  simp only [counters,live,active,mem_filter,mem_univ,true_and,arrival,C.T.starts]
  split <;> simp_all

theorem still_valid (xs : List ι) (h : History ι k) (v : ℚ) (as : List (Arrival (Fin k)))
    (q : RecordState.State C.n m k)
    (hv : v + xs.length*C.P ≤ C.U)
    (hq : q.val = record C.d as)
    (ho : Ordered m as) (hc : checked C.d C.η C.n as) (hg : C.legal h)
    (ht : ∀ i ∈ xs, atMost (C.T.first i) as)
    (hs : xs.Pairwise (fun i j => C.T.first i ≤ C.T.first j))
    (hf : ∀ i ∈ xs, i ∉ h.map Prod.fst) (hn : xs.Nodup) :
    Valid C.η C.n 0 C.U C.ok (C.lives h) (C.counters as) (C.tree xs (some q) h v) := by
  induction xs generalizing h v as q with
  | nil =>
    apply Valid.leaf
    right
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hv
    refine ⟨by simpa [terminal] using hv,?_,fun ht' => ⟨hg,ht'⟩⟩
    exact fun j => checked_safe ho C.padded_slots hc C.upper (by positivity) j.1 (C.T.first j.2)
  | cons i xs ih =>
    obtain ⟨hstart,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hn',hn⟩ := List.nodup_cons.mp hn
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hv
    rw [tree,stages,List.map_cons,game,stage]
    apply valid_options
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · apply valid_fixed
      exact ih h _ as q (by linarith [C.price]) hq ho hc hg
        (fun j hj => ht j (List.mem_cons_of_mem _ hj)) hs
        (fun j hj => hf j (List.mem_cons_of_mem _ hj)) hn
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp ha
    have hal := (List.mem_filter.mp hc').2
    have hp : I.profit i ≤ C.P := by simp [allowed] at hal; exact hal.2.1
    have hv' : (v+I.profit i) + xs.length*C.P ≤ C.U := by linarith
    have ht' := ht i List.mem_cons_self
    apply valid_task (C.z_nonneg i c)
    intro b _
    let a := C.arrival i c b
    change Valid C.η C.n 0 C.U C.ok (C.lives ((i,c)::h))
      (fun j => if j ∈ active (I := I) i c then C.counters as j + Coin.tokens (C.z i c) b
        else C.counters as j)
      (C.tree xs (C.next q.val i c b) ((i,c)::h) (v+I.profit i))
    rw [← C.counters_cons,next,hq]
    change Valid _ _ _ _ _ _ _ (C.tree xs (C.admit (record C.d (a::as))) _ _)
    cases hq' : C.admit (record C.d (a::as)) with
    | none =>
      apply failed
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) xs.length) C.price]
    | some r =>
      have ho' : Ordered m (a::as) := .cons ho ht' (C.T.length i) (C.T.ends i)
      obtain ⟨hr,htest⟩ := (C.admit_spec (a := a) ht' ho (C.T.length i)
        (C.T.ends i)).2 r hq'
      apply ih _ _ _ _ hv' hr ho' ⟨hc,htest⟩ _ _ hs _ hn
      · refine ⟨List.nodup_cons.mpr ⟨hf i List.mem_cons_self,hg.1⟩,?_⟩
        intro p hmem
        rcases List.mem_cons.mp hmem with rfl|hmem
        · exact hal
        · exact hg.2 p hmem
      · exact fun j hj => (head_time (a := a) ht').trans (hstart j hj)
      · intro j hj
        rw [List.map_cons,List.mem_cons]
        exact fun hh => hh.elim (fun he => hn' ((show j = i from he) ▸ hj))
          (hf j (List.mem_cons_of_mem _ hj))

theorem valid :
    Valid C.η C.n 0 C.U C.ok (fun _ => 0) (fun _ => 0)
      (C.tree C.T.ids.reverse C.initial [] 0) := by
  refine C.still_valid C.T.ids.reverse [] 0 []
    ⟨fun _ => RecordState.empty,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    (by simp [U]) rfl .nil trivial ?_ ?_ ?_ ?_ ?_
  · simp [legal]
  · simp [atMost]
  · simpa only [List.pairwise_reverse] using C.T.sorted
  · simp
  · simpa using C.T.nodup

end SAP.Cells.Fixed.Config
