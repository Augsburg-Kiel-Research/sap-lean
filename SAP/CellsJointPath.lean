/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsJointStep

@[expose] public section

/-! Any explicit comparison gives a path through the optimal prefix
representatives. The telescoping charge is at most the deficit from the
best purely explicit answer. -/
namespace SAP.Cells.Board
open DSA.Sweep Explicit
variable {ι : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    [DecidableEq ι]

theorem switch {xs : List ι} {p q : ι → B.Arc} {s : B.Vertex}
    (h : ∀ i ∈ xs, p i = q i) (hp : B.graph.routed p xs s) :
    B.graph.routed q xs s ∧ B.graph.charge q xs = B.graph.charge p xs := by
  constructor
  · induction xs generalizing s with
    | nil => trivial
    | cons i xs ih =>
      rw [Graph.routed,← h _ List.mem_cons_self]
      exact ⟨hp.1,ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi)) hp.2⟩
  · unfold Graph.charge
    exact congrArg List.sum (List.map_congr_left fun i hi =>
      congrArg B.graph.loss (h i hi).symm)

theorem path {z : ι → ℕ} (hz : B.legal B.T.ids z)
    (xs seen : List ι) (hs : seen.reverse ++ xs = B.T.ids.reverse)
    (v : B.Vertex) (hv : B.legal seen v.val)
    (he : labels I seen xs v.val = labels I seen xs z) :
    ∃ p : ι → B.Arc, B.graph.routed p xs v ∧
      (∀ i ∈ xs, (p i).task = i ∧ (p i).code = z i ∧
        ∀ j ∈ B.past i, I.Meet i j → (p i).src.val j = z j) ∧
      B.graph.charge p xs + value I seen v.val + value I xs z ≤ I.value B.base.tasks := by
  induction xs generalizing seen v with
  | nil =>
    have h : seen = B.T.ids := by simpa using congrArg List.reverse hs
    subst seen
    refine ⟨fun i => ⟨i,v,v,0⟩,trivial,by simp,?_⟩
    simpa [Graph.charge,value,Sweep.score] using B.baseline hv
  | cons i xs ih =>
    have hsub : i::seen ⊆ B.T.ids := by
      have h : xs.reverse ++ (i::seen) = B.T.ids := by simpa using congrArg List.reverse hs
      rw [← h]
      exact fun _ hj => List.mem_append_right _ hj
    have hz' : B.legal (i::seen) z := by
      obtain ⟨h₁,h₂⟩ := (check_iff _ _ _).mp hz
      exact (check_iff _ _ _).mpr ⟨fun j hj => h₁ j (hsub hj),
        fun j hj l hl => h₂ j (hsub hj) l (hsub hl)⟩
    obtain ⟨a,ha,hn⟩ := B.extend hs v (z i) (B.transfer (B.fresh hs).1 hz' hv he)
    obtain ⟨ht,hv',_,_,hd,hk,_⟩ := (B.mem_edges hs).mp ha
    rw [hn] at hk
    have hs' : (i::seen).reverse ++ xs = B.T.ids.reverse := by simpa using hs
    obtain ⟨p,hp,hprops,hval⟩ := ih (i::seen) hs' a.dst hd (hk.trans (labels_put he))
    let q := Function.update p i a
    have hq : q i = a := by simp [q]
    have eq (j : ι) (hj : j ∈ xs) : p j = q j := by
      have hji : j ≠ i := fun e => (B.fresh hs).2.1 (e ▸ hj)
      simp [q,hji]
    obtain ⟨route,hcharge⟩ := B.switch eq hp
    refine ⟨q,?_,?_,?_⟩
    · rw [Graph.routed,hq]
      exact ⟨ha,route⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · rw [hq]
        refine ⟨ht,hn,?_⟩
        rw [(B.splits hs).1,hv']
        exact fun l hl hm => agree he l hl (.inr hm)
      · rw [← eq _ hj]
        exact hprops j hj
    · have hcharge' : B.graph.charge q (i::xs) = B.graph.loss a + B.graph.charge p xs := by
        rw [← hcharge]
        simp [Graph.charge,hq]
      have hval' : value I (i::xs) z = pay I i (z i) + value I xs z := rfl
      rw [hcharge',B.fee_eq hs ha,hn,hval']
      linarith

theorem comparison {a : Answer ι}
    (ha : Allowed I B.grid B.permit B.T.ids a) {x : ι → Fin k → ℚ}
    (hf : ∀ i c, 0 < x i c → Free I B.lo B.width a i c) :
    ∃ p : ι → B.Arc, B.graph.routed p B.T.ids.reverse B.graph.start ∧
      (∀ i c, 0 < x i c → B.graph.allowed (p i) c = true) ∧
      B.T.ids.reverse.Pairwise (fun i j => ∀ c, 0 < x i c →
        B.T.last i < B.graph.limit (p j) c) ∧
      B.graph.charge p B.T.ids.reverse + I.value a.tasks ≤ I.value B.base.tasks := by
  let z := encode B.grid a
  obtain ⟨p,hr,hp,hv⟩ := B.path (z := z) ((check_iff _ _ _).mpr ha.good)
    B.T.ids.reverse [] (by simp) B.initial (localTest I B.grid B.permit).empty rfl
  have prop (i : ι) := hp i (List.mem_reverse.mpr (B.T.all i))
  have clear (i c j) (h : 0 < x i c) (hm : I.Meet i j) (hn : z j ≠ 0) :
      B.openCell j (z j) c := by
    have ht := (encode_ne _ _ _).mp hn
    rw [openCell,show z j = encode B.grid a j from rfl,ha.encode_eq ht]
    exact (hf i c h).2 j ht hm
  refine ⟨p,hr,?_,?_,?_⟩
  · intro i c h
    obtain ⟨ht,hn,hs⟩ := prop i
    change B.mayUse (p i) c = true
    rw [mayUse,decide_eq_true_eq,hn,ht]
    refine ⟨by simp [z,encode,(hf i c h).1],?_⟩
    intro j hj hne hm
    rw [hs _ hj hm] at hne ⊢
    exact clear i c j h hm hne
  · have hs : B.T.ids.reverse.Pairwise (fun i j => B.T.first i ≤ B.T.first j) := by
      simpa only [List.pairwise_reverse] using B.T.sorted
    apply hs.imp
    intro i j hij c h
    obtain ⟨ht,hn,_⟩ := prop j
    change B.T.last i < B.limit (p j) c
    rw [limit,ht,hn]
    split
    · exact B.T.ends i
    · rename_i hno
      apply lt_of_not_ge
      intro hji
      have ha' := (B.T.starts i j).mp ⟨hij,hji⟩
      exact hno (.inr (clear i c j h ⟨ha'.1.trans_lt (I.valid j),ha'.2⟩
        (fun e => hno (.inl e))))
  · have he : I.value a.tasks = value I B.T.ids z := by
      rw [← ha.tasks,score_eq I B.grid B.T.nodup]
      rfl
    rw [he]
    simpa [value,Sweep.score] using hv

end SAP.Cells.Board
