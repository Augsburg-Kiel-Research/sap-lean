/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Placement

@[expose] public section

/-! Lift a real-address comparison to an independent subset of the
listed placements. Witnesses occur at input start times. -/
namespace SAP.Contact
open Dissection Finset
variable {ι : Type} (P : Classes ι)

def Witness (i : ι) (t : ℚ) : Prop :=
  P.X.Active i t ∧ (i ∈ P.J → P.τ*P.room i < P.X.height i ∧
    ∀ j ∈ P.rest, P.X.Active j t → P.X.height j ≤ P.room i)

variable {P} {y : ι → ℝ} {i : ι}

theorem witness (hy : P.X.Fits P.s y) (i : ι) : ∃ j, Witness P i (P.X.start j) := by
  by_cases hi : i ∈ P.J
  · obtain ⟨hn,hb⟩ := mem_filter.mp hi
    obtain ⟨k,hk,hmin⟩ := P.witness hn
    obtain ⟨ht,hm⟩ := mem_filter.mp hk
    have common : ∃ l, P.X.Active i (P.X.start l) ∧ P.X.Active k (P.X.start l) := by
      rcases le_total (P.X.start i) (P.X.start k) with h|h
      · exact ⟨k,⟨h,hm.2⟩,le_rfl,P.X.valid k⟩
      · exact ⟨i,⟨le_rfl,P.X.valid i⟩,h,hm.1⟩
    obtain ⟨l,h₁,h₂⟩ := common
    refine ⟨l,h₁,fun _ => ⟨hb,?_⟩⟩
    intro j hj hj'
    rw [← hmin]
    exact le_sub_iff_add_le.mpr <| hy.pair (Classes.mem_rest hj).1 (Classes.mem_tall ht).1
      (Classes.distinct hj ht) (P.X.meet_of_active hj' h₂)
  · exact ⟨i,⟨le_rfl,P.X.valid i⟩,fun h => (hi h).elim⟩

variable [DecidableEq ι] {ids : List ι} {S G : List ℚ} {a : Answer ι}

theorem lift_at (W : ι → ℚ → Prop)
    (pick : ∀ i ∈ a.tasks, ∃ j, P.X.Active i (P.X.start j) ∧ W i (P.X.start j)) {b l u : Finset ι}
    (h : Listing P.X b l u P.r S G a) (all : ∀ i, i ∈ ids) :
    ∃ t : Finset (Place P.X), Legal (data P.X).ok t ∧
      (∀ p ∈ t, p ∈ candidates P.X ids S G ∧ W p.val.1 p.val.2.2 ∧
        p.val.2.1 = a.addr p.val.1) ∧ t.image (data P.X).name = a.tasks ∧
      t.sum (data P.X).weight = P.X.value a.tasks := by
  let c := data P.X
  have ex (i : a.tasks) :
      ∃ p ∈ candidates P.X ids S G, c.name p = i.val ∧ c.addr p = a.addr i.val ∧
        W i.val p.val.2.2 := by
    obtain ⟨j,hj,hw⟩ := pick _ i.property
    obtain ⟨p,hp,hn,ha,ht⟩ := placement h all i.property hj
    exact ⟨p,hp,hn,ha,ht.symm ▸ hw⟩
  let f (i : a.tasks) := (ex i).choose
  have spec (i : a.tasks) : f i ∈ candidates P.X ids S G ∧ c.name (f i) = i.val ∧
      c.addr (f i) = a.addr i.val ∧ W i.val (f i).val.2.2 := (ex i).choose_spec
  let t := a.tasks.attach.image f
  have hl : Legal c.ok t := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    have hn : i.val ≠ j.val := fun e => ne (congrArg f (Subtype.ext e))
    rw [Candidates.ok,(spec i).2.1,(spec j).2.1,(spec i).2.2.1,(spec j).2.2.1]
    exact ⟨hn,fun hm => by exact_mod_cast h.valid.sep i i.property j j.property hn hm⟩
  have he : t.image c.name = a.tasks := by
    ext i
    constructor
    · intro hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      rw [(spec j).2.1]
      exact j.property
    · intro hi
      let j : a.tasks := ⟨i,hi⟩
      exact mem_image.mpr ⟨f j,mem_image_of_mem _ (mem_attach _ j),(spec j).2.1⟩
  refine ⟨t,hl,?_,he,(c.profit hl).symm.trans (congrArg P.X.value he)⟩
  intro p hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  change _ ∧ W (c.name (f j)) _ ∧ c.addr (f j) = a.addr (c.name (f j))
  rw [(spec j).2.1]
  exact ⟨(spec j).1,(spec j).2.2.2,(spec j).2.2.1⟩

theorem lift (hy : P.X.Fits P.s y) {b l u : Finset ι}
    (h : Listing P.X b l u P.r S G a) (all : ∀ i, i ∈ ids) :
    ∃ t : Finset (Place P.X), Legal (data P.X).ok t ∧
      (∀ p ∈ t, p ∈ candidates P.X ids S G ∧ Witness P p.val.1 p.val.2.2 ∧
        p.val.2.1 = a.addr p.val.1) ∧ t.image (data P.X).name = a.tasks ∧
      t.sum (data P.X).weight = P.X.value a.tasks :=
  lift_at (P := P) (Witness P) (fun i _ => by
    obtain ⟨j,hj⟩ := witness hy i
    exact ⟨j,hj.1,hj⟩) h all

end SAP.Contact
