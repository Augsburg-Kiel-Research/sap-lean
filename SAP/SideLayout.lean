/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.SideWitness

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι} {l u : Finset ι}
    {a : Answer ι} {S G : List ℚ} {ids : List ι}

theorem Witnesses.layout (h : Witnesses P l u)
    (ht : 0 < P.τ) (ht' : P.τ ≤ 1) (hr : 2*P.r < P.d)
    (hr' : 2*P.r < P.X.capacity) (hm : P.d + P.r ≤ P.X.capacity)
    (all : ∀ i, i ∈ ids) (ha : Listing P.X (large P) l u P.r S G a)
    (lo : ∀ i ∈ l, P.τ*(a.addr i+P.X.height i) ≤ P.X.height i)
    (up : ∀ i ∈ u, P.τ*(flip P.X a.addr i+P.X.height i) ≤ P.X.height i) :
    ∃ t, Layout P t (candidates P.X ids S G) ∧ t.sum (data P.X).weight = P.X.value a.tasks := by
  obtain ⟨t,legal,valid,he,v⟩ :=
    lift_at (P := P) (seenAt P l u) (fun i _ => h.choose i) ha all
  have cases (p) (hp : p ∈ t) : p.val.1 ∈ l ∪ u ∨ P.d ≤ height p := by
    have hh := mem_image_of_mem (data P.X).name hp
    rw [he,ha.tasks,union_assoc] at hh
    exact (mem_union.mp hh).symm.imp_right fun h => (large_spec hm).2.1 _ h
  have small (p) (hp : p ∈ (bands P t).small) : p.val.1 ∈ l ∪ u := by
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    exact (cases p hp).resolve_right (mem_filter.mp hs).2
  have left (p) (hp : p ∈ t) (hl : p.val.1 ∈ l) :=
    lower_info (p := p) (a := a) hr' (ha.lower _ hl).2 (valid _ hp).2.2 (lo _ hl)
  have right (p) (hp : p ∈ t) (hu : p.val.1 ∈ u) :=
    upper_info (p := p) (a := a) hr' (ha.upper _ hu).2 (valid _ hp).2.2 (up _ hu)
  refine ⟨t,⟨legal,fun i hi => (valid i hi).1,fun i hi => starts (valid i hi).1,
    ?_,?_,?_,ht,ht',hr⟩,v⟩
  · intro p hp
    have mem := (mem_filter.mp hp).1
    exact (mem_union.mp (small p hp)).elim (fun hl => (left p mem hl).2)
      (fun hu => (right p mem hu).2)
  · intro q hq j hj act dir
    have mem := (mem_filter.mp hq).1
    have w := (valid q mem).2.1
    rcases mem_union.mp (small q hq) with hl | hu
    · have h' := dir (left q mem hl).1
      have jl := (mem_union.mp (small j hj)).resolve_right fun ju =>
        Bool.false_ne_true (h'.symm.trans (right j (mem_filter.mp hj).1 ju).1)
      exact w.1 hl _ jl act
    · exact w.2 hu _ (small j hj) act
  · intro p hp
    exact (cases p hp).imp_left fun hu => (union_subset h.lower h.upper) hu

variable {tag : ι ↪ Fin (Fintype.card ι)} {M : Menu (Place P.X)} {root : Disk (Place P.X)}
    {B : ℕ} {γ : ℚ} {t : Finset (Place P.X)}

theorem Layout.recover (D : Layout P t (candidates P.X ids S G)) (hd : 0 < P.d)
    (hg : 0 ≤ γ) (hc : 1 + B * rate P.X.capacity P.d P.τ ≤ M.cap)
    (lists : M.ids = candidates P.X ids S G) (frame : ∀ p ∈ M.ids, p ∈ root.inside)
    (part : Partitionable (candidates P.X ids S G) tag M root B (γ/4)) :
    (1-γ)*t.sum (data P.X).weight ≤ P.X.value (M.solve (data P.X) root).tasks := by
  let w := Payments.cost t (data P.X).weight (bands P t).pay
  have hn (e) : 0 ≤ w e := sum_nonneg fun i _ => by
    split
    · exact P.X.profit_nonneg _
    · exact le_rfl
  have seg : Segments (candidates P.X ids S G) tag (Payments.segments t (bands P t).pay) :=
    by rw [← paid_eq (P := P) (t := t)]; exact D.segments
  obtain ⟨iso,loss,plan⟩ := part _ seg w (fun e _ => hn e)
  have mem (p) (hp : p ∈ t) : p ∈ M.ids := lists.symm ▸ D.member p hp
  exact M.recover_paid (data P.X) root (bands P t) iso hg D.legal mem
    (fun p hp => frame p (mem p hp)) loss (plan.tree D hd hc)

end SAP.Contact.Drawing
