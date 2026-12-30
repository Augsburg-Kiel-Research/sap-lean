/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsNetworkPath
public import SAP.CellsJointOutput

@[expose] public section

/-!
# An unconditional cell solver on additive networks

At each arrival the network chooses an arc. A single longest-path pass
fixes the reference reward. The cell planner then optimizes against this
reference for every profit guess. The selected solution contains an actual
path, a partial assignment and rational addresses obtained from DSA.
-/
namespace SAP.Cells.Network
open Fixed.Config

structure Solution (ι E : Type) (k : ℕ) where
  route : List E
  cell : ι → Option (Fin k)
  addr : ι → ℚ

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    (N : Network ι σ E k) [DecidableEq ι] [Fintype ι] [DecidableEq σ] [DecidableEq E]

def score (I : Instance ι) (s : Solution ι E k) :=
  N.rewardOf s.route + I.value (assigned s.cell)

structure Valid (s : Solution ι E k) : Prop where
  route : N.Route B.T.ids.reverse N.start s.route
  allow : ∀ i c, s.cell i = some c → N.permitted B.T i c B.T.ids.reverse s.route
  fits : I.Fits (assigned s.cell) (fun i => (s.addr i:ℝ))
  bounds : ∀ i c, s.cell i = some c →
    B.lo c ≤ s.addr i ∧ s.addr i + I.height i ≤ B.lo c + B.width c

def fallback : Solution ι E k := ⟨N.best B.T.ids.reverse N.start,fun _ => none,fun _ => 0⟩

omit [DecidableEq E] in
theorem fallback_valid : N.Valid B (N.fallback B) := by
  refine ⟨N.best_route _ _,by simp [fallback],?_,by simp [fallback]⟩
  simpa [fallback,assigned] using I.empty

omit [DecidableEq ι] [DecidableEq E] in
theorem fallback_value : N.score I (N.fallback B) = N.value B.T.ids.reverse N.start := by
  simp [score,fallback,assigned,Instance.value,value]

def placed (η : ℚ) (w : Walk ι E k) : Solution ι E k :=
  let f := assigns w.2
  ⟨raw w,f,addresses I η B.lo B.width (B.group f) f⟩

def good (C : Fixed.Config I m k) (w : Walk ι E k) :=
  C.ok w.2 ∧ N.Route B.T.ids.reverse N.start (raw w) ∧
  ∀ p ∈ w.2, N.permitted B.T p.1 p.2 B.T.ids.reverse (raw w)

instance goodDec (C : Fixed.Config I m k) (w : Walk ι E k) : Decidable (N.good B C w) := by
  unfold good
  infer_instance

omit [DecidableEq E] [DecidableEq σ] in
theorem placed_valid (hb : B.Bounds) {C : Fixed.Config I m k} (hw : C.width = B.width)
    {w : Walk ι E k} (h : N.good B C w) :
    N.Valid B (placed B C.η w) := by
  obtain ⟨ho,hr,hf⟩ := h
  have g := B.prepared hb hw ho
  exact ⟨hr,fun i c hi => hf (i,c) ((pair_iff ho.1.1).mp hi),
    g.fits C.accuracy C.upper (fun i hi => (assigned_iff _ _).mp hi),
    fun _ _ hi => g.in_cell C.accuracy C.upper (B.grouped.mpr hi)⟩

def candidate (C : Fixed.Config I m k) :=
  let w := (Graph.play C (N.graph B.T)).1
  if N.good B C w then placed B C.η w else N.fallback B

theorem candidate_valid (hb : B.Bounds) {C : Fixed.Config I m k} (hw : C.width = B.width) :
    N.Valid B (N.candidate B C) := by
  simp only [candidate]
  split
  · exact N.placed_valid B hb hw (by assumption)
  · exact N.fallback_valid B

theorem candidate_value {C : Fixed.Config I m k} (hT : C.T = B.T)
    (ho : Graph.ok C (N.graph B.T) (Graph.play C (N.graph B.T)).1) :
    N.score I (N.candidate B C) =
      N.value B.T.ids.reverse N.start +
        Graph.net I (N.graph B.T) (Graph.play C (N.graph B.T)).1 := by
  have ho' := ho
  rw [← hT] at ho'
  obtain ⟨hr,hp,hv⟩ := N.completed ho'
  rw [hT] at hr hp hv
  have hg : N.good B C (Graph.play C (N.graph B.T)).1 := ⟨ho.1,hr,hp⟩
  simp only [candidate,ite_eq_left hg,score,placed,profit_eq ho.1.1.1,Graph.net]
  linarith

def trials (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :=
  let C := B.config hb η hη h1
  N.fallback B :: B.T.ids.map fun i => N.candidate B (C.guess i)

theorem trials_valid (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32)
    {s : Solution ι E k} (hs : s ∈ N.trials B hb η hη h1) : N.Valid B s := by
  rcases List.mem_cons.mp hs with rfl|hs
  · exact N.fallback_valid B
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    exact N.candidate_valid B hb rfl

theorem trial_score (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32)
    {es : List E} (hr : N.Route B.T.ids.reverse N.start es)
    {x : ι → Fin k → ℚ} (A : Fractional I B.width η x)
    (hf : ∀ i c, 0 < x i c → N.permitted B.T i c B.T.ids.reverse es) :
    ∃ b ∈ N.trials B hb η hη h1,
      N.rewardOf es + (1-11*η)*fractionalValue I x ≤ N.score I b := by
  let C := B.config hb η hη h1
  let G := N.graph B.T
  obtain ⟨p,hroute,hp,hcomp,hv⟩ := N.follow B.T hr hf
  have he := Graph.some_guess C G p A (fun i c hc => ⟨rfl,hp i c hc⟩)
    hroute hcomp (by simp only [C,Board.config]; omega) (by simp only [C,Board.config]; omega)
  change -G.charge p B.T.ids.reverse + (1-11*η)*fractionalValue I x ≤ 0 ∨
    ∃ i ∈ B.T.ids, Graph.ok (C.guess i) G (Graph.play (C.guess i) G).1 ∧
      -G.charge p B.T.ids.reverse + (1-11*η)*fractionalValue I x ≤
        Graph.net I G (Graph.play (C.guess i) G).1 at he
  rcases he with he | ⟨i,hi,ho,hl⟩
  · exact ⟨N.fallback B,List.mem_cons_self,by rw [N.fallback_value]; linarith⟩
  · refine ⟨N.candidate B (C.guess i),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩),?_⟩
    rw [N.candidate_value B rfl ho]
    linarith

def solve (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :=
  ((N.trials B hb η hη h1).argmax (N.score I)).getD (N.fallback B)

theorem solve_spec (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    let b := N.solve B hb η hη h1
    N.Valid B b ∧ ∀ es, N.Route B.T.ids.reverse N.start es →
      ∀ x, Fractional I B.width η x →
      (∀ i c, 0 < x i c → N.permitted B.T i c B.T.ids.reverse es) →
      N.rewardOf es + (1-11*η)*fractionalValue I x ≤ N.score I b := by
  have h : N.solve B hb η hη h1 ∈ (N.trials B hb η hη h1).argmax (N.score I) := by
    unfold solve
    cases he : (N.trials B hb η hη h1).argmax (N.score I) with
    | none => simp [trials] at he
    | some => rfl
  refine ⟨N.trials_valid B hb η hη h1 (List.argmax_mem h),?_⟩
  intro es hr x A hf
  obtain ⟨_,hs,hl⟩ := N.trial_score B hb η hη h1 hr A hf
  exact hl.trans (List.le_of_mem_argmax hs h)

end SAP.Cells.Network
