/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Plan

@[expose] public section

/-! Interface to the orthogonal dissection theorem. Its input is a finite
family of pairwise disjoint closed horizontal and vertical segments with
nonnegative rational weights. There is no bound on how many segments
belong to one task. -/
namespace SAP.Contact.Drawing
open Dissection Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}

def Segments (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))
    (F : Finset (Bands.Segment (Place X))) :=
  (∀ e ∈ F, ∃ w : Wall, ∀ x y, covers L tag x y e ↔ w.on x y) ∧
  ∀ e ∈ F, ∀ f ∈ F, ∀ x y, covers L tag x y e → covers L tag x y f → e = f

def Partitionable (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))
    (M : Menu (Place X)) (root : Disk (Place X)) (B : ℕ) (δ : ℚ) : Prop :=
  ∀ F, Segments L tag F → ∀ w : Bands.Segment (Place X) → ℚ,
    (∀ e ∈ F, 0 ≤ w e) → ∃ iso, (F \ iso).sum w ≤ δ*F.sum w ∧ Plan L tag M iso B root

variable {P : Classes ι} {t : Finset (Place P.X)} {L : List (Place P.X)}
    {tag : ι ↪ Fin (Fintype.card ι)}

theorem Layout.segments (D : Layout P t L) : Segments L tag (paid P t) := by
  refine ⟨?_,fun e he f hf _ _ h k => D.unique he hf h k⟩
  intro e he
  rcases e with p|⟨p,T⟩
  · have hp := D.member p ((bands P t).paid_bar he)
    refine ⟨.vertical (time tag p) (bar L p hp),fun x y => ⟨?_,?_⟩⟩
    · rintro ⟨_,h,h'⟩
      exact ⟨h',h.symm⟩
    · rintro ⟨h,h'⟩
      exact ⟨hp,h'.symm,h⟩
  · obtain ⟨v,hv⟩ := (bands P t).paid_closed he
    refine ⟨.horizontal (center p) v,fun x y => ⟨?_,?_⟩⟩
    · rintro ⟨h,h'⟩
      exact ⟨(hv _).mp h,h'.symm⟩
    · rintro ⟨h,h'⟩
      exact ⟨(hv _).mpr h,h'.symm⟩

private theorem segments_eq {α β : Type} (a b : DecidableEq β) (u : Finset α)
    (pay : α → Finset β) : @Payments.segments α β a u pay = @Payments.segments α β b u pay := by
  rw [Subsingleton.elim a b]

theorem paid_eq : paid P t = Payments.segments t (bands P t).pay := by
  exact segments_eq _ _ _ _

theorem isolates {S G : List ℚ} {ids : List ι} {M : Menu (Place P.X)}
    {root : Disk (Place P.X)} {B : ℕ} {γ : ℚ}
    (hy : P.X.Feasible P.s) (hd : 0 < P.d) (hm : P.d + P.r ≤ P.X.capacity)
    (ht : 0 < P.τ) (ht' : P.τ ≤ 1) (hr : 2*P.r < P.d)
    (hc : 1 + B * rate P.X.capacity P.d P.τ ≤ M.cap)
    (part : Partitionable (candidates P.X ids S G) tag M root B (γ/4)) :
    Isolates P γ M root S G ids := by
  intro l u a hl hu ha s legal valid he
  have cases (p) (hp : p ∈ s) : p.val.1 ∈ P.J ∨ P.d ≤ height p := by
    have h := mem_image_of_mem (data P.X).name hp
    rw [he,ha.tasks] at h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact .inr ((large_spec hm).2.1 _ h)
      · exact .inl (hl h)
    · exact .inl (hu h)
  have explicit (p) (hp : p ∈ (bands P s).small) : p.val.1 ∈ P.J := by
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact (cases p hp).resolve_right (mem_filter.mp h).2
  have tall : P.H ⊆ s.image (data P.X).name := by
    rw [he,ha.tasks]
    exact subset_trans (show P.H ⊆ large P from subset_union_left)
      (subset_trans subset_union_left subset_union_left)
  have D : Layout P s (candidates P.X ids S G) := by
    refine ⟨legal,fun i hi => (valid i hi).1,fun i hi => starts (valid i hi).1,
      ?_,?_,?_,ht,ht',hr⟩
    · intro p hp
      obtain ⟨hn,hb⟩ := mem_filter.mp (explicit p hp)
      obtain ⟨k,hk,hmin⟩ := P.witness hn
      obtain ⟨hH,hm⟩ := mem_filter.mp hk
      obtain ⟨q,hq,eq⟩ := mem_image.mp (tall hH)
      change q.val.1 = k at eq
      subst k
      have neq : p.val.1 ≠ q.val.1 := Classes.distinct
        (mem_filter.mp (mem_filter.mp hn).1).1 hH
      have close := narrow (legal p (mem_filter.mp hp).1 q hq
        (fun e => neq (congrArg (fun p => p.val.1) e))) hm
      change inward p + height p/2 ≤ P.residual q.val.1 at close
      rw [hmin] at close
      obtain ⟨y,hy⟩ := hy
      exact ⟨(mul_le_mul_of_nonneg_left close ht.le).trans hb.le,
        by linarith only [close,(Classes.room_bounds hy hn).2,positive p]⟩
    · intro q hq j hj act _
      obtain ⟨hb,hk⟩ := (valid q (mem_filter.mp hq).1).2.1.2 (explicit q hq)
      exact (mul_le_mul_of_nonneg_left (hk _ (mem_filter.mp (mem_filter.mp hj).2).1 act)
        ht.le).trans hb.le
    · intro p hp
      exact (cases p hp).imp_left fun h => (mem_filter.mp (mem_filter.mp h).1).1
  let w := Payments.cost s (data P.X).weight (bands P s).pay
  have hn (e) : 0 ≤ w e := sum_nonneg fun i _ => by
    split
    · exact P.X.profit_nonneg _
    · exact le_rfl
  have seg : Segments (candidates P.X ids S G) tag (Payments.segments s (bands P s).pay) :=
    by rw [← paid_eq (P := P) (t := s)]; exact D.segments
  obtain ⟨iso,loss,plan⟩ := part _ seg w (fun e _ => hn e)
  exact ⟨bands P s,iso,loss,plan.tree D hd hc⟩

end SAP.Contact.Drawing
