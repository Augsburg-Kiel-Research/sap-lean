/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSlotPermission

@[expose] public section

/-!
# Joint optimization over slot paths and task assignments

The objective credits every chosen arc in full. Arbitrary signed arc
rewards, restriction to prescribed terminal states and separate tests
on the two edges require no change to the fractional loss factor.
-/
namespace SAP.Cells.SlotGraph
open Quantitative.Path.Slots Network

variable {ι σ E : Type} {X : Instance ι} {m k q : ℕ}
    (P : SlotGraph ι σ E m k q) (A : Board X m k)

def board : Board (data A.T) m k where
  T := schedule A.T
  grid := []
  permit := fun _ _ => false
  lo := A.lo
  width := A.width

theorem bounds (hb : A.Bounds) : (board A).Bounds := ⟨hb.positive,hb.bottom,hb.top,hb.sep⟩

def result (a : Solution (Label ι m) (Arc ι σ E) k) : Solution ι E k :=
  ⟨read a.route,back a.cell,fun i => a.addr (orig i)⟩

variable [LinearOrder ι] [Fintype ι] [DecidableEq σ] [DecidableEq E]

structure Valid (b : Solution ι E k) : Prop where
  route : P.Route (List.finRange m) P.start b.route
  allow : ∀ i c, b.cell i = some c → P.Permits A.T i c b.route
  fits : X.Fits (assigned b.cell) (fun i => (b.addr i:ℝ))
  bounds : ∀ i c, b.cell i = some c →
    A.lo c ≤ b.addr i ∧ b.addr i + X.height i ≤ A.lo c + A.width c

omit [DecidableEq E] in
theorem project_spec {a : Solution (Label ι m) (Arc ι σ E) k}
    (ha : (P.check A.T).Valid P.diagram (board A) a) :
    P.Valid A (result a) ∧ (data A.T).value (assigned a.cell) =
      X.value (assigned (result a).cell) := by
  have hr := ha.route
  change P.diagram.Route (schedule A.T).ids.reverse P.start a.route at hr
  rw [schedule_stages] at hr
  have hp := P.decode hr
  rw [dates] at hp
  have hi (j) := (show j ∈ stages A.T from List.mem_mergeSort.mpr (all A.T j))
  have hm := ha.allow
  change ∀ i c, a.cell i = some c → (P.check A.T).permits (schedule A.T) P.diagram i c
    (schedule A.T).ids.reverse a.route at hm
  rw [schedule_stages] at hm
  have he : assigned a.cell = (assigned (back a.cell)).map orig := by
    apply assigned_eq
    intro t
    cases hh : a.cell (point t) with
    | none => rfl
    | some c => exact (P.no_point A.T hr (hi _) (hm _ _ hh)).elim
  refine ⟨⟨hp,?_,?_,fun _ _ h => ha.bounds _ _ h⟩,by rw [he,Quantitative.Path.Slots.value]; rfl⟩
  · intro i c h
    exact (P.permission A.T hr (hi _) (ordered A.T)).mp (hm _ _ h)
  · have hf := ha.fits
    rw [he] at hf
    exact project A.T hf

def solve (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    Option (Solution ι E k) :=
  ((P.check A.T).solve P.diagram (board A) (bounds _ hb) η hη h1).map result

theorem solve_spec (hb : A.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) :
    (∀ b ∈ P.solve A hb η hη h1, P.Valid A b) ∧
    ∀ es, P.Route (List.finRange m) P.start es →
      ∀ x, Fractional X A.width η x →
      (∀ i c, 0 < x i c → P.Permits A.T i c es) →
      ∃ b ∈ P.solve A hb η hη h1,
        P.pay es + (1-11*η)*fractionalValue X x ≤ P.pay b.route + X.value (assigned b.cell) := by
  obtain ⟨hv,hs⟩ := (P.check A.T).solve_spec P.diagram (board A) (bounds _ hb) η hη h1
  constructor
  · intro b hb'
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb'
    exact (P.project_spec A (hv a ha)).1
  · intro es hr x hx hp
    rw [← dates A.T] at hr
    obtain ⟨ys,hy,rfl⟩ := P.encode hr
    have hr' : P.diagram.Route (board A).T.ids.reverse P.diagram.start ys := by
      change P.diagram.Route (schedule A.T).ids.reverse P.start ys
      rw [schedule_stages]
      exact hy
    obtain ⟨a,ha,hh⟩ := hs ys hr' (extend m x) (fractional A.T hx) (by
      intro j c hj
      change (P.check A.T).permits (schedule A.T) P.diagram j c (schedule A.T).ids.reverse ys
      rw [schedule_stages]
      rcases Quantitative.Path.Slots.cases j with ⟨i,rfl⟩ | ⟨t,rfl⟩
      · exact (P.permission A.T hy (List.mem_mergeSort.mpr (all A.T _)) (ordered A.T)).mpr
          (hp i c hj)
      · exact False.elim (lt_irrefl (0:ℚ) hj))
    rw [P.pay_read,P.pay_read,profit,(P.project_spec A (hv _ ha)).2] at hh
    exact ⟨result a,Option.map_eq_some_iff.mpr ⟨a,ha,rfl⟩,hh⟩

omit [LinearOrder ι] [Fintype ι] [DecidableEq E] [DecidableEq σ] in
theorem sizes (d : ℕ) (hd : ∀ t s, (P.edges t s).length ≤ d) :
    ((P.check A.T).diagram P.diagram).vertices.length = P.vertices.length*((m+1)^q+1) ∧
    ∀ i s, (((P.check A.T).diagram P.diagram).edges i s).length ≤ (d+1)*(m+1)^q := by
  obtain ⟨hv,he⟩ := Witness.sizes (schedule A.T) P.diagram P.flags
  refine ⟨hv,fun i s => (he i s).trans (Nat.mul_le_mul_right _ ?_)⟩
  rcases Quantitative.Path.Slots.cases i with ⟨i,rfl⟩ | ⟨t,rfl⟩
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · change ((P.edges t s.1).map Sum.inr).length ≤ _
    rw [List.length_map]
    exact (hd _ _).trans (Nat.le_succ _)

end SAP.Cells.SlotGraph
