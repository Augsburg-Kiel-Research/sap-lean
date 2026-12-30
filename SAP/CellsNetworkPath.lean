/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsNetworkSound

@[expose] public section

/-! Any comparison route has a replayable path in the charged graph.
The charge telescopes exactly to the longest-path deficit. -/
namespace SAP.Cells.Network

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ} (T : Schedule I m)
    (N : Network ι σ E k) [DecidableEq ι] [DecidableEq σ]

theorem reroute {xs : List ι} {p q : ι → E × ℚ} {s : σ}
    (h : ∀ i ∈ xs, p i = q i) (hp : (N.graph T).routed p xs s) :
    (N.graph T).routed q xs s ∧ (N.graph T).charge q xs = (N.graph T).charge p xs := by
  constructor
  · induction xs generalizing s with
    | nil => trivial
    | cons i xs ih =>
      rw [Graph.routed,← h _ List.mem_cons_self]
      exact ⟨hp.1,ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi)) hp.2⟩
  · unfold Graph.charge
    exact congrArg List.sum (List.map_congr_left fun i hi =>
      congrArg (N.graph T).loss (h i hi).symm)

theorem path {xs : List ι} {s : σ} {es : List E} (hr : N.Route xs s es)
    (ys : List ι) (hs : ys ++ xs = T.ids.reverse) (hn : xs.Nodup) :
    ∃ p : ι → E × ℚ, (N.graph T).routed p xs s ∧
      xs.map (fun i => (p i).1) = es ∧
      (N.graph T).charge p xs + N.rewardOf es = N.value xs s := by
  induction xs generalizing s es ys with
  | nil =>
    cases es with
    | nil => exact ⟨fun i => ⟨(N.edges i s).head (N.total i s),0⟩,trivial,rfl,by
        simp [Graph.charge,value,best,read,table,rewardOf]⟩
    | cons => contradiction
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
      let a := (e,N.fee T i s e)
      have ha : a ∈ (N.graph T).edges i s := List.mem_map.mpr ⟨e,hr.1,rfl⟩
      obtain ⟨p,hp,he,hv⟩ := ih hr.2 (ys++[i]) (by simpa using hs) hn
      let q := Function.update p i a
      have hq : q i = a := by simp [q]
      have eq (j : ι) (hj : j ∈ xs) : p j = q j := by
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [q,hji]
      obtain ⟨route,hcharge⟩ := N.reroute T eq hp
      refine ⟨q,?_,?_,?_⟩
      · rw [Graph.routed,hq]
        exact ⟨ha,route⟩
      · rw [List.map_cons,hq,← he]
        exact congrArg (List.cons e) (List.map_congr_left fun j hj => congrArg Prod.fst (eq j hj).symm)
      · have hcharge' : (N.graph T).charge q (i::xs) =
            (N.graph T).loss a + (N.graph T).charge p xs := by
          rw [← hcharge]
          simp [Graph.charge,hq]
        have hv' : N.rewardOf (e::es) = N.reward e + N.rewardOf es := rfl
        rw [hcharge',(N.edge T hs ha).2,hv']
        simp only [a] at *
        linarith

omit [DecidableEq σ] in
theorem compatible {xs : List ι} {p : ι → E × ℚ} {x : ι → Fin k → ℚ}
    (hn : xs.Nodup)
    (h : ∀ i ∈ xs, ∀ c, 0 < x i c →
        N.permitted T i c xs (xs.map (fun i => (p i).1))) :
    (∀ i ∈ xs, ∀ c, 0 < x i c → N.allowed (p i).1 c = true) ∧
    xs.Pairwise (fun i j => ∀ c, 0 < x i c → T.last i < N.limit (p j).1 c) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨ha,hc⟩ := ih hn (by
      intro j hj c he
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa only [List.map_cons,permitted,ite_eq_right hji] using
        h j (List.mem_cons_of_mem _ hj) c he)
    have ht (c : Fin k) (he : 0 < x i c) :=
      (N.permitted_head T).mp (h i List.mem_cons_self c he)
    constructor
    · intro j hj c he
      rcases List.mem_cons.mp hj with rfl|hj
      · exact (ht c he).1
      · exact ha j hj c he
    · refine List.pairwise_cons.mpr ⟨?_,hc⟩
      exact fun j hj c he => (ht c he).2 _ (List.mem_map.mpr ⟨j,hj,rfl⟩)

theorem follow {es : List E} (hr : N.Route T.ids.reverse N.start es)
    {x : ι → Fin k → ℚ}
    (h : ∀ i c, 0 < x i c → N.permitted T i c T.ids.reverse es) :
    ∃ p : ι → E × ℚ, (N.graph T).routed p T.ids.reverse N.start ∧
      (∀ i c, 0 < x i c → (N.graph T).allowed (p i) c = true) ∧
      T.ids.reverse.Pairwise (fun i j => ∀ c, 0 < x i c → T.last i < (N.graph T).limit (p j) c) ∧
      (N.graph T).charge p T.ids.reverse + N.rewardOf es = N.value T.ids.reverse N.start := by
  have hn := List.nodup_reverse.mpr T.nodup
  obtain ⟨p,hp,he,hv⟩ := N.path T hr [] rfl hn
  subst es
  obtain ⟨ha,hc⟩ := N.compatible T hn fun i _ => h i
  exact ⟨p,hp,fun i => ha i (List.mem_reverse.mpr (T.all i)),hc,hv⟩

end SAP.Cells.Network
