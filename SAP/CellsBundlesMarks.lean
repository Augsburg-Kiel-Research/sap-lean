/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBundlesOutput

@[expose] public section

/-! Marked intervals with explicit bundles, tiny cells and stored gap
answers. Earlier marks are announced before their starts, keeping the
exact same name test for the two kinds of tasks in the current group. -/
namespace SAP.Cells.Marks

variable {ι α J : Type} {I : Instance ι} {m k : ℕ} (A : Board I m k)
    (P : Marks A.T J k) (B : Bundles ι α k)
    [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq J]

structure Reservation (js : List J) (d : ι → Option α) : Prop where
  menu : ∀ i, ∀ p ∈ d i, p ∈ B.choices i
  allow : ∀ i c, B.takes i (d i) c → P.offered js i c
  distinct : ∀ i j, i ≠ j → I.Meet i j →
    ∀ c, B.takes i (d i) c → ¬ B.takes j (d j) c

def vacantCell (js : List J) (d : ι → Option α) (i : ι) (c : Fin k) : Prop :=
  P.offered js i c ∧ d i = none ∧ ∀ j, B.takes j (d j) c → ¬I.Meet i j

structure JointValid (b : Bundles.Result ι α J k) : Prop where
  sequence : P.ordered b.route
  exactFit : P.Reservation A B b.route b.bundle
  permission : ∀ i c, b.cell i = some c → P.vacantCell A B b.route b.bundle i c
  fits : I.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    A.lo c ≤ b.addr i ∧ b.addr i + I.height i ≤ A.lo c + A.width c

def joint (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) : Bundles.Result ι α J k :=
  let b := B.solve A P.network P.idle hb η hη h1
  ⟨selected b.route,b.bundle,b.cell,b.addr⟩

theorem joint_spec (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    let b := P.joint A B hb η hη h1
    P.JointValid A B b ∧
    ∀ js, P.ordered js → ∀ d, P.Reservation A B js d →
      ∀ x, Fractional I A.width η x →
      (∀ i c, 0 < x i c → P.vacantCell A B js d i c) →
      P.prize none js + I.value (assigned d) + (1-11*η)*fractionalValue I x ≤
        P.prize none b.route + I.value (assigned b.bundle) + I.value (assigned b.cell) := by
  let b := B.solve A P.network P.idle hb η hη h1
  obtain ⟨hh,hscore⟩ := B.solve_spec A P.network P.idle hb η hη h1
  have hr : P.network.Route A.T.ids.reverse none b.route := hh.route
  have allow (i c) (h : P.network.permitted A.T i c A.T.ids.reverse b.route) :
      P.offered (selected b.route) i c :=
    (P.permission hr (sorted A) (List.mem_reverse.mpr (A.T.all i))).1 h
  constructor
  · refine ⟨P.ordered_of_route hr,⟨hh.exactFit.menu,?_,hh.exactFit.distinct⟩,?_,hh.fits,hh.bounds⟩
    · exact fun i c hc => allow _ _ (hh.exactFit.allow i c hc)
    · intro i c hi
      obtain ⟨hp,hq⟩ := hh.permission i c hi
      exact ⟨allow i c hp,hq⟩
  · intro js ho d hd x F h
    obtain ⟨es,hroute,he,heager⟩ := P.announce A.T.ids.reverse (sorted A) none js ho
      (fun j _ => ⟨List.mem_reverse.mpr (A.T.all _),by simp⟩)
    have perm (i c) (hc : P.offered js i c) : P.network.permitted A.T i c A.T.ids.reverse es := by
      apply (P.permission hroute (sorted A) (List.mem_reverse.mpr (A.T.all i))).2 heager
      change P.offered (selected es) i c
      rwa [he]
    have hl := hscore es hroute d
      ⟨hd.menu,fun i c hc => perm i c (hd.allow i c hc),hd.distinct⟩ x F
      (fun i c hc => ⟨perm _ _ (h i c hc).1,(h i c hc).2⟩)
    change P.network.rewardOf es + _ + _ ≤
      P.network.rewardOf b.route + I.value (assigned b.bundle) + I.value (assigned b.cell) at hl
    change _ ≤ P.prize none (selected b.route) +
      I.value (assigned b.bundle) + I.value (assigned b.cell)
    rw [← he,← P.rewards hroute,← P.rewards hr]
    linarith only [hl]

end SAP.Cells.Marks
