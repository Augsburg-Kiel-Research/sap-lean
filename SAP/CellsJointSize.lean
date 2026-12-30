/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsJointOutput

@[expose] public section

/-! Polynomial bounds on the vertices, arcs per vertex, and combined
states for a fixed number of cells, height threshold and accuracy. -/
namespace SAP.Cells.Board
open DSA.Sweep Explicit
variable {ι : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    [DecidableEq ι] [Fintype ι]

def clock (I : Instance ι) (ids : List ι) (hn : ids.Nodup) (hs : ∀ i, i ∈ ids) :
    Schedule I (Fintype.card ι) :=
  { Fixed.schedule I ids hn hs with
    ids := (I.arrivals ids).reverse
    nodup := List.nodup_reverse.mpr (I.arrivals_nodup hn)
    all := fun i => List.mem_reverse.mpr (I.mem_arrivals.mpr (hs i))
    sorted := List.pairwise_reverse.mpr ((I.arrivals_sorted ids).imp fun h => Fixed.rank_mono I h) }

omit [Fintype ι] in
theorem rows_bound (ids : List ι) (hn : ids.Nodup) (q : ℕ)
    (hbig : ∀ i ∈ ids, ∀ b, B.permit i b → I.capacity ≤ q * I.height i)
    (seen xs : List ι) (hs : I.arrivals ids = seen.reverse ++ xs) :
    (B.allRows seen xs).length ≤ (seen.length+1)*(1+ids.length*(B.grid.length+1))^q := by
  induction seen generalizing xs with
  | nil =>
    simp [allRows,row,Sweep.dp]
    exact Nat.one_le_pow _ _ (by omega)
  | cons i seen ih =>
    have sub : i::seen ⊆ ids := by
      intro j hj
      apply I.mem_arrivals.mp
      rw [hs]
      exact List.mem_append_left _ (List.mem_reverse.mpr hj)
    have h := Sweep.sparse (localTest I B.grid B.permit) sub
      (frontier_count I B.grid B.permit hn hs hbig) (pay := pay I)
    rw [allRows,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _ (by simpa using hs)) h

omit [Fintype ι] in
theorem vertices_bound (ids : List ι) (hn : ids.Nodup) (q : ℕ)
    (hor : B.T.ids = (I.arrivals ids).reverse)
    (hbig : ∀ i ∈ ids, ∀ b, B.permit i b → I.capacity ≤ q * I.height i) :
    B.graph.vertices.length ≤ (ids.length+1)*(1+ids.length*(B.grid.length+1))^q := by
  have h := B.rows_bound ids hn q hbig B.T.ids [] (by simp [hor])
  rw [hor,List.length_reverse,(I.arrivals_perm ids).length_eq] at h
  change B.table.attach.length ≤ _
  rw [List.length_attach,table,hor]
  exact h

omit [Fintype ι] in
theorem edges_bound (i : ι) (v : B.Vertex) :
    (B.graph.edges i v).length ≤ B.graph.vertices.length * (B.grid.length+1) := by
  change (B.edges i v).length ≤ B.table.attach.length * _
  unfold edges
  generalize B.table.attach = vs
  induction vs with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih ((List.length_filter_le _ _).trans_eq List.length_range)

omit [Fintype ι] in
theorem states_bound (C : Fixed.Config I m k) :
    (Graph.states C B.graph).length ≤ B.graph.vertices.length *
      ((2*(⌈1/C.η⌉₊*C.N))^(2*⌈16/C.η^2⌉₊) * 2 * (C.N+1))^k + 1 := by
  rw [Graph.states_length]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  rw [← RecordState.length_states]
  exact Scale.polynomial C.accuracy (by linarith [C.upper] : C.η ≤ 1) C.padded C.slots k

theorem outputs_bound (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    (B.outputs hb η hη h1).length ≤ Fintype.card ι+1 := by
  have eq : B.T.ids.toFinset = Finset.univ := by ext; simp [B.T.all]
  rw [outputs,List.length_cons,← Finset.card_univ,← eq,List.toFinset_card_of_nodup B.T.nodup]
  exact Nat.add_le_add_right ((List.length_filter_le _ _).trans_eq (List.length_map _)) _

end SAP.Cells.Board
