/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMarksPermission

@[expose] public section

/-! The disjoint-mark solver. Gap rewards may be the values of previously
solved subintervals. They and the selected marks are paid in full, so the
fractional loss is incurred only on tasks assigned at this level. -/
namespace SAP.Cells.Marks
variable {ι J : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    (P : Marks B.T J k) [Fintype ι] [DecidableEq ι] [DecidableEq J]

structure Result (ι J : Type) (k : ℕ) where
  marks : List J
  cell : ι → Option (Fin k)
  addr : ι → ℚ

structure Valid (b : Result ι J k) : Prop where
  sequence : P.ordered b.marks
  permission : ∀ i c, b.cell i = some c → P.offered b.marks i c
  fits : I.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    B.lo c ≤ b.addr i ∧ b.addr i + I.height i ≤ B.lo c + B.width c

def solve (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) : Result ι J k :=
  let b := P.network.solve B hb η hη h1
  ⟨selected b.route,b.cell,b.addr⟩

omit [DecidableEq ι] [DecidableEq J] [Fintype ι] in
theorem sorted : B.T.ids.reverse.Pairwise (fun i j => B.T.first i ≤ B.T.first j) := by
  simpa only [List.pairwise_reverse] using B.T.sorted

theorem solve_spec (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    let b := P.solve B hb η hη h1
    P.Valid B b ∧
    ∀ js, P.ordered js → ∀ x, Fractional I B.width η x →
      (∀ i c, 0 < x i c → P.offered js i c) →
      P.prize none js + (1-11*η)*fractionalValue I x ≤
        P.prize none b.marks + I.value (assigned b.cell) := by
  let b := P.network.solve B hb η hη h1
  obtain ⟨hh,hscore⟩ := P.network.solve_spec B hb η hη h1
  have hr : P.network.Route B.T.ids.reverse none b.route := hh.route
  constructor
  · refine ⟨P.ordered_of_route hr,?_,hh.fits,hh.bounds⟩
    intro i c hi
    exact (P.permission hr (sorted B) (List.mem_reverse.mpr (B.T.all i))).1 (hh.allow i c hi)
  · intro js ho x A hx
    obtain ⟨es,hroute,he,heager⟩ := P.announce B.T.ids.reverse (sorted B) none js ho
      (fun j _ => ⟨List.mem_reverse.mpr (B.T.all _),by simp⟩)
    have h : ∀ i c, 0 < x i c → P.network.permitted B.T i c B.T.ids.reverse es := by
      intro i c hi
      apply (P.permission hroute (sorted B) (List.mem_reverse.mpr (B.T.all i))).2 heager
      change P.offered (selected es) i c
      rw [he]
      exact hx i c hi
    have hl := hscore es hroute x A h
    change P.network.rewardOf es + _ ≤ P.network.rewardOf b.route + I.value (assigned b.cell) at hl
    change _ ≤ P.prize none (selected b.route) + I.value (assigned b.cell)
    rw [← he,← P.rewards hroute,← P.rewards hr]
    exact (add_assoc _ _ _).le.trans ((add_le_add_right hl _).trans (add_assoc _ _ _).symm.le)

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem sizes :
    P.network.vertices.length = P.marks.length+1 ∧
    ∀ i v, (P.network.edges i v).length ≤ P.marks.length+1 := by
  refine ⟨by simp [network],?_⟩
  intro i v
  simp only [network,choices,List.length_cons,List.length_map]
  exact Nat.add_le_add_right (List.length_filter_le _ _) _

end SAP.Cells.Marks
