/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsJointStep

@[expose] public section

/-! Reconstruction uses the placements written on the actual path,
not the unrelated optimal prefix of its final vertex. -/
namespace SAP.Cells.Board
open DSA.Sweep Explicit Fixed.Config

variable {ι : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    [DecidableEq ι]

def chosen : List B.Arc → ι → ℕ
  | [] => fun _ => 0
  | e::es => put (chosen es) e.task e.code

def safe (seen : List ι) (u : ι → ℕ) (j : ι) (c : Fin k) :=
  j ∈ seen ∧ u j = 0 ∧ ∀ l ∈ seen, u l ≠ 0 → I.Meet j l → B.openCell l (u l) c

structure Live (seen xs : List ι) (v : B.Vertex) (w : Graph.W ι B.Arc k) : Prop where
  good : B.legal seen (B.chosen w.1)
  same : labels I seen xs v.val = labels I seen xs (B.chosen w.1)
  clear : ∀ p ∈ w.2, B.safe seen (B.chosen w.1) p.1 p.2
  total : B.graph.lossOf w.1 + value I seen (B.chosen w.1) = value I seen v.val
  final : xs = [] → I.value B.base.tasks ≤ value I seen v.val

omit [DecidableEq ι] in
theorem overlap {j i : ι} (h : I.Meet j i) : B.T.first i ≤ B.T.last j := by
  rcases le_total (I.start j) (I.start i) with hji|hij
  · exact ((B.T.starts j i).mpr ⟨hji,h.2⟩).2
  · exact ((B.T.starts i j).mpr ⟨hij,h.1⟩).1.trans (B.T.length j)

theorem stays {i j : ι} {c : Fin k} {a : B.Arc} {seen : List ι} {u : ι → ℕ}
    (hi : i ∉ seen) (ht : a.task = i) (hs : B.safe seen u j c)
    (hf : B.T.last j < B.graph.limit a c) :
    B.safe (i::seen) (put u i a.code) j c := by
  obtain ⟨hj,hj',hs⟩ := hs
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  refine ⟨List.mem_cons_of_mem _ hj,by simp [put,hji,hj'],?_⟩
  intro l hl hn hm
  rcases List.mem_cons.mp hl with rfl|hl
  · simp only [put,ite_true] at hn ⊢
    change B.T.last j < B.limit a c at hf
    rw [limit,ht] at hf
    split at hf
    · exact Or.resolve_left (by assumption) hn
    · exact False.elim (not_lt_of_ge (B.overlap hm) hf)
  · have hli : l ≠ i := fun e => hi (e ▸ hl)
    simp only [put,hli,ite_false] at hn ⊢
    exact hs l hl hn hm

theorem new_safe {i : ι} {seen xs : List ι} {v : B.Vertex} {a : B.Arc}
    {u : ι → ℕ} {c : Fin k} (hs : seen.reverse ++ i::xs = B.T.ids.reverse)
    (he : a ∈ B.graph.edges i v)
    (hkey : labels I seen (i::xs) v.val = labels I seen (i::xs) u)
    (hy : B.graph.allowed a c) :
    B.safe (i::seen) (put u i a.code) i c := by
  obtain ⟨ht,hv,_⟩ := (B.mem_edges hs).mp he
  change B.mayUse a c = true at hy
  rw [mayUse,decide_eq_true_eq,ht,hv,(B.splits hs).1] at hy
  obtain ⟨hz,hu⟩ := hy
  refine ⟨List.mem_cons_self,by simp [put,hz],?_⟩
  intro l hl hn hm
  rcases List.mem_cons.mp hl with rfl|hl
  · simp [put,hz] at hn
  · have hli : l ≠ i := fun e => (B.fresh hs).1 (e ▸ hl)
    simp only [put,hli,ite_false,← agree hkey l hl (.inr hm)] at hn ⊢
    exact hu l hl hn hm

theorem transition {i : ι} {seen xs : List ι} {v : B.Vertex} {a : B.Arc}
    {es : List B.Arc} {h : History ι k} (hs : seen.reverse ++ i::xs = B.T.ids.reverse)
    (prev : B.Live seen (i::xs) v (es,h)) (he : a ∈ B.graph.edges i v)
    (hf : ∀ p ∈ h, B.T.last p.1 < B.graph.limit a p.2) :
    B.Live (i::seen) xs a.dst (a::es,h) := by
  obtain ⟨ht,_,_,hz,_,hk,_,hend⟩ := (B.mem_edges hs).mp he
  have hi := (B.fresh hs).1
  have hc : B.chosen (a::es) = put (B.chosen es) i a.code := by rw [chosen,ht]
  constructor
  · rw [hc]
    exact B.transfer_put a.code hi hz prev.good prev.same.symm
  · rw [hc]
    exact hk.trans (agree_next prev.same _)
  · intro p hp
    rw [hc]
    exact B.stays hi ht (prev.clear _ hp) (hf p hp)
  · rw [hc,value,Sweep.score_put _ hi]
    have hl := B.fee_eq hs he
    have ho := prev.total
    simp only [Graph.lossOf,List.map_cons,List.sum_cons,value] at ho hl ⊢
    linarith
  · exact hend

theorem valid_path {C : Fixed.Config I m k} (hT : C.T = B.T)
    {seen : List ι} {v : B.Vertex} {w : Graph.W ι B.Arc k}
    (h : Graph.Prefix C B.graph seen v w) (xs : List ι)
    (hs : seen.reverse ++ xs = B.T.ids.reverse) :
    B.Live seen xs v w := by
  induction h generalizing xs with
  | beginPath =>
    refine ⟨(localTest I B.grid B.permit).empty,rfl,by simp,by simp [Graph.lossOf,value,Sweep.score],?_⟩
    intro hn
    subst xs
    have he : B.T.ids = [] := by simpa using (congrArg List.reverse hs).symm
    have ha : Allowed I B.grid B.permit B.T.ids B.base := run_allowed _ _ _ _
    have ht : B.base.tasks = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hm := (ha.2 _ hi).1
      simp [he] at hm
    simp [ht,Instance.value,value,Sweep.score]
  | @skip seen v es h i a old edge free ih =>
    have hs' : seen.reverse ++ i::xs = B.T.ids.reverse := by simpa using hs
    exact B.transition hs' (ih _ hs') edge (fun p hp => by rw [← hT]; exact free p hp)
  | @take seen v es h i a c old edge free yes ih =>
    have hs' : seen.reverse ++ i::xs = B.T.ids.reverse := by simpa using hs
    have prev := ih _ hs'
    have h' := B.transition hs' prev edge (fun p hp => by rw [← hT]; exact free p hp)
    refine ⟨h'.good,h'.same,?_,h'.total,h'.final⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · simp only [chosen,((B.mem_edges hs').mp edge).1]
      exact B.new_safe hs' edge prev.same yes
    · exact h'.clear _ hp

def explicitAnswer (es : List B.Arc) := decode B.grid B.T.ids (B.chosen es)

theorem read_path {C : Fixed.Config I m k} (hT : C.T = B.T)
    {v : B.Vertex} {w : Graph.W ι B.Arc k}
    (h : Graph.Prefix C B.graph C.T.ids v w) :
    let a := B.explicitAnswer w.1
    I.Valid a ∧ I.value B.base.tasks - B.graph.lossOf w.1 ≤ I.value a.tasks ∧
    ∀ p ∈ w.2, Free I B.lo B.width a p.1 p.2 := by
  rw [hT] at h
  have H := B.valid_path hT h [] (by simp)
  refine ⟨((check_iff _ _ _).mp H.good).valid,?_,?_⟩
  · rw [explicitAnswer,score_eq I B.grid B.T.nodup]
    have hv := H.total
    have hl := H.final rfl
    unfold value at hv hl
    linarith
  · intro p hp
    obtain ⟨_,hz,hf⟩ := H.clear _ hp
    refine ⟨fun ht => ((selected B.grid).mp ht).2 hz,?_⟩
    intro j hj hm
    obtain ⟨hj',hn⟩ := (selected B.grid).mp hj
    exact hf _ hj' hn hm

end SAP.Cells.Board
