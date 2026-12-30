/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterCheck

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

variable [Fintype ι] {t : Finset (Place P.X)} {L : List (Place P.X)} {p q : Place P.X}
    {a : Answer ι} {S G : List ℚ} {ids : List ι}
    (h : Draw P y l u far col t L)

include h in
theorem Draw.layout : Layout P (pieces P t false) L := by
  have sub : pieces P t false ⊆ t := filter_subset _ _
  refine ⟨fun p hp q hq => h.legal p (sub hp) q (sub hq),
    fun p hp => h.member p (sub hp),fun p hp => h.clock p (h.member p (sub hp)),
    ?_,fun _ hp _ hq ha _ => h.witness hp hq ha,?_,h.geom.pos,h.geom.unit,h.geom.gap⟩
  · intro p hp
    obtain ⟨hp,hu,_⟩ := h.old hp
    exact (mem_union.mp hu).elim (fun hl => (h.lower p hp hl).2.2)
      (fun hr => (h.upper p hp hr).2)
  · intro p hp
    exact (h.ordinary hp).imp_left fun hu => (mem_filter.mp (h.chosen.near hu.1)).1

include h in
theorem Draw.rules : Rules P (pieces P t) L far := by
  have color (p) (hp : p ∈ pieces P t true) : parity (height p) = col :=
    (h.chosen.group _ (h.extra hp).2.2 (h.extra hp).2.1).2
  exact ⟨h.layout,h.clock,fun p hp => h.member p (h.extra hp).1,fun _ => h.offer,
    fun p hp q hq => (color p hp).trans (color q hq).symm,split_legal P t h.legal,
    fun _ hp _ hq => h.witness hp hq,fun _ hq _ hp => h.scale hq hp,
    fun _ hq _ hp _ hl _ => h.narrow hq hp hl⟩

theorem draw (g : Geometry P y) (c : Chosen P y l u far col)
    (all : ∀ i, i ∈ ids) (ha : Listing P.X (large P) l u P.r S G a)
    (lo : ∀ i ∈ l, P.τ*(a.addr i+P.X.height i) ≤ P.X.height i)
    (up : ∀ i ∈ u, P.τ*(flip P.X a.addr i+P.X.height i) ≤ P.X.height i)
    (keep : ∀ i ∈ l, (a.addr i:ℝ) ≤ y i ∧
      (0 < (1:ℕ) → (P.X.height i:ℝ) ≤ y i → P.X.height i ≤ a.addr i)) :
    ∃ t, Rules P (pieces P t) (candidates P.X ids S G) far ∧
      (both (pieces P t)).sum (data P.X).weight = P.X.value a.tasks := by
  obtain ⟨t,leg,hv,he,v⟩ :=
    lift_at (P := P) (watch P) (fun i _ => watching P i) ha all
  refine ⟨t,Draw.rules (y := y) (l := l) (u := u) (col := col) ?_,
    (split_sum P t leg).trans v⟩
  refine ⟨g,c,leg,fun _ hp => starts hp,fun p hp => (hv p hp).1,
    fun p hp => (hv p hp).2.1,?_,?_,?_⟩
  · intro p hp
    have hh := mem_image_of_mem (Contact.data P.X).name hp
    rw [he,ha.tasks,union_assoc] at hh
    exact (mem_union.mp hh).symm.imp_right fun h => (large_spec g.large).2.1 _ h
  · intro p hp hl
    have eq := (hv p hp).2.2
    have old := lower_info (p := p) (a := a) g.room (ha.lower _ hl).2 eq (lo _ hl)
    refine ⟨?_,?_,old.2⟩
    · unfold bot; rw [eq]; exact (keep _ hl).1
    · unfold bot; rw [eq]; exact (keep _ hl).2 Nat.zero_lt_one
  · intro p hp hu
    have old := upper_info (p := p) (a := a) g.room (ha.upper _ hu).2 (hv p hp).2.2 (up _ hu)
    exact ⟨of_decide_eq_true old.1,old.2⟩

end SAP.Outer
