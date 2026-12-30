/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBundlesValue

@[expose] public section

/-! Joint solver for exact bundles and fractional cells. The loss is
charged only to the fractional assignments. -/
namespace SAP.Cells.Bundles

variable {ι α σ E : Type} {I : Instance ι} {m k : ℕ}
    (A : Board I m k) (N : Network ι σ E k) (B : Bundles ι α k)
    (idle : Idle N m) [DecidableEq ι] [Fintype ι]
    [DecidableEq α] [DecidableEq σ] [DecidableEq E]

structure Result (ι α E : Type) (k : ℕ) where
  route : List E
  bundle : ι → Option α
  cell : ι → Option (Fin k)
  addr : ι → ℚ

structure Valid (b : Result ι α E k) : Prop where
  route : N.Route A.T.ids.reverse N.start b.route
  exactFit : B.Exact A.T N b.bundle b.route
  permission : ∀ i c, b.cell i = some c → B.Free A.T N b.bundle b.route i c
  fits : I.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    A.lo c ≤ b.addr i ∧ b.addr i + I.height i ≤ A.lo c + A.width c

def result (b : Network.Solution ι (Arc ι α E m k) k) : Result ι α E k :=
  ⟨b.route.map Arc.raw,fun i => retrieve i b.route,b.cell,b.addr⟩

omit [DecidableEq α] [DecidableEq σ] [DecidableEq E] in
theorem project {b : Network.Solution ι (Arc ι α E m k) k}
    (hb : (B.network A.T N idle).Valid A b) :
    B.Valid A N (result b) ∧ (B.network A.T N idle).score I b =
      N.rewardOf (result b).route + I.value (assigned (result b).bundle) +
        I.value (assigned (result b).cell) := by
  obtain ⟨hr,d,h⟩ := B.unpack A.T N idle (List.nodup_reverse.mpr A.T.nodup) hb.route
  have he : (result b).bundle = d := by
    funext i
    change retrieve i b.route = _
    exact (congrArg (retrieve i) h.symm).trans
      (B.retrieve_pack A.T N d _ hr (List.mem_reverse.mpr (A.T.all i)))
  have ht := (B.route A.T N idle d (v := fun _ => 0) (List.nodup_reverse.mpr A.T.nodup) hr).mp
    (by rw [h]; exact hb.route)
  have hd := (B.exact_iff A.T N d _).mp ht
  refine ⟨⟨hr,by rw [he]; exact hd,?_,hb.fits,hb.bounds⟩,?_⟩
  · intro i c hi
    rw [he]
    apply (B.free_iff A.T N idle d hr hd i c).mp
    rw [h]
    exact hb.allow i c hi
  · rw [he]
    have hv := B.reward_full A.T N idle d hr
    rw [h] at hv
    exact congrArg (· + I.value (assigned b.cell)) hv

def solve (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :=
  result ((B.network A.T N idle).solve A hb η hη h1)

theorem solve_spec (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    let b := B.solve A N idle hb η hη h1
    B.Valid A N b ∧
    ∀ es, N.Route A.T.ids.reverse N.start es → ∀ d, B.Exact A.T N d es →
      ∀ x, Fractional I A.width η x →
      (∀ i c, 0 < x i c → B.Free A.T N d es i c) →
      N.rewardOf es + I.value (assigned d) + (1-11*η)*fractionalValue I x ≤
        N.rewardOf b.route + I.value (assigned b.bundle) + I.value (assigned b.cell) := by
  obtain ⟨h,hscore⟩ := (B.network A.T N idle).solve_spec A hb η hη h1
  obtain ⟨valid,eq⟩ := B.project A N idle h
  refine ⟨valid,?_⟩
  intro es hr d hd x F h
  have ht := (B.route A.T N idle d (v := fun _ => 0) (List.nodup_reverse.mpr A.T.nodup) hr).mpr
    ((B.exact_iff A.T N d es).mpr hd)
  have hl := hscore _ ht x F (fun i c hc => (B.free_iff A.T N idle d hr hd i c).mpr (h i c hc))
  rw [B.reward_full A.T N idle d hr,eq] at hl
  exact hl

end SAP.Cells.Bundles
