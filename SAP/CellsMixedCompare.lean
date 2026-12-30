/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedPlace

@[expose] public section

/-!
# Scoring the mixed comparison

The price of each retained task is its chosen fractional profit on
its own level. Such a task cannot meet a lower slot, since the rank
of its lifetime parameter is at most every intersected slot rank.
-/
namespace SAP.Mixed
open Finset Tiny Cells Cells.Levels
open Quantitative.Cutoff (e η n)
open Quantitative.Path.Sweep (Here)
open Menu (Item controls)
open Controls (path)

variable {ι : Type} [Fintype ι] [LinearOrder ι] {m : ℕ} {P : Classes ι} {T : Schedule P.X m}
    {rows : Answer ι} {y : ι → ℝ} {D : ι → Bool} {i : ι}
    {code : ι → Item P.X P.r m} {f : Fin m → Controls.Frame (Item P.X P.r m)}

def levelPrice (P : Classes ι) (rows : Answer ι) (a : ℕ) (g : ℤ) (i : ι) :=
  if i ∈ chosen P rows a g then Position.mass * P.X.profit i else 0

namespace Plan
variable (h : Plan P T rows y code f) (hd : Position.Sides P y D)
    {a : ℕ} (ha : a ∈ range n)

include h

theorem avoids {g : ℤ} {gs : List ℤ} (hs : ∀ u ∈ gs, g < u) :
    Avoid ((controls T P.r h.layout.radius).sweep T) (levelPrice P rows a) (h.layer a g)
      (gs.map (h.layer a)) (path f) := by
  intro u hu i _ hp x hx hk hh
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  have hi : i ∈ chosen P rows a l := by
    change levelPrice P rows a l i ≠ 0 at hp
    exact of_not_not fun h => hp (ite_eq_right h)
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  have ht := (mem_filter.mp hi).1
  let C := controls T P.r h.layout.radius
  let F := C.profile P.X m
  have he' : F.rank a (C.scalar x.2) = g := of_decide_eq_true hk
  rw [(Controls.mem_path _ _).mp hx] at he'
  have hu := h.scalar (t := x.1) (near ht) hh
  rw [Profile.rank,ite_eq_left ((pos ht).trans_le hu)] at he'
  exact (hs l hl).not_ge (he.symm.trans_le ((group_mono a (order (pos ht) hu)).trans_eq he'))

include hd ha in
theorem against :
    let C := controls T P.r h.layout.radius
    Against (C.sweep T) (levelPrice P rows a) η (path f) (C.rules T h.layout.room.le a) := by
  let C := controls T P.r h.layout.radius
  have hh (gs : List ℤ) (hs : gs.Pairwise (· < ·)) :
      Against (C.sweep T) (levelPrice P rows a) η (path f) (gs.map (h.layer a)) := by
    induction gs with
    | nil => exact Against.nil
    | cons g gs ih =>
      have sub : chosen P rows a g ⊆ P.s := fun _ hi =>
        Position.sub_near P (near (mem_filter.mp (mem_filter.mp hi).1).1)
      obtain ⟨x,hx,hp,ho⟩ := assign (h.layout.fits.restrict sub) (Profile.place P.r a g)
        (fun i c => (h.layer a g).Permits (C.sweep T) i c (path f))
        (fun _ hi => h.place hd ha hi)
      obtain ⟨hl,hs⟩ := List.pairwise_cons.mp hs
      exact Against.cons (l := h.layer a g) (x := x) hx (fun i _ => (hp i).le)
        (fun i c hi _ => ho i c hi) (h.avoids hl) (ih hs)
  exact hh _ ((C.profile P.X m).ordered a)

theorem gain (a : ℕ) :
    Levels.gain (levelPrice P rows a)
      ((controls T P.r h.layout.radius).rules T h.layout.room.le a) (List.finRange m) =
        Position.mass * P.X.value (retained P rows a) := by
  let F := (controls T P.r h.layout.radius).profile P.X m
  let gs := F.indices a
  let vals := fun g => amount (levelPrice P rows a) (h.layer a g) (List.finRange m)
  have he : (gs.sort (· ≤ ·)).toFinset = gs := by ext; simp
  have hv (g) : vals g = ∑ i ∈ retained P rows a,
      if group a (level (z P rows i)) = g then Position.mass * P.X.profit i else 0 := by
    have hh (i : ι) : Window.Inside T (List.finRange m) i := fun _ _ => List.mem_finRange _
    change (∑ i, if Window.Inside T (List.finRange m) i then levelPrice P rows a g i else 0) = _
    simp only [hh,ite_true,levelPrice,chosen,mem_filter,ite_and]
    rw [← sum_filter]
    simp
  change (((gs.sort (· ≤ ·)).map (h.layer a)).map
    (fun l => amount (levelPrice P rows a) l (List.finRange m))).sum = _
  rw [List.map_map]
  change ((gs.sort (· ≤ ·)).map vals).sum = _
  rw [← List.sum_toFinset vals (sort_nodup _ _),he]
  simp_rw [hv]
  rw [sum_comm,Instance.value,mul_sum]
  apply sum_congr rfl
  intro i hi
  have ht := (mem_filter.mp hi).1
  have hm : group a (level (z P rows i)) ∈ gs := by
    have hh := F.rank_mem a (x := z P rows i) (h.z_mem (near ht))
    rwa [Profile.rank,ite_eq_left (pos ht)] at hh
  exact sum_ite_eq_of_mem _ _ _ hm

theorem pay :
    let C := controls T P.r h.layout.radius
    (C.sweep T).pay (path f) = P.X.value P.H + P.X.value rows.tasks := by
  let C := controls T P.r h.layout.radius
  have hc : ∀ i, C.label (code i) = i := h.owner
  obtain ⟨s,hs⟩ := h.drawn.walk hc h.valid
  have he : (C.explicit (path f)).tasks = P.H ∪ rows.tasks := by
    ext i
    rw [h.drawn.chosen hc,mem_union]
    constructor
    · rintro ⟨d,h|h⟩
      · exact Or.inl h
      · exact Or.inr h.1
    · rintro (hi|hi)
      · exact ⟨false,Or.inl hi⟩
      · exact ⟨side rows i,Or.inr ⟨hi,rfl⟩⟩
  have hd : Disjoint P.H rows.tasks := disjoint_left.mpr fun i hi hi' =>
    h.layout.not_tall hi' (mem_filter.mp hi).2
  exact (C.pay_explicit T hs (Controls.path_time _)).trans
    ((congrArg P.X.value he).trans (sum_union hd))

include hd ha in
theorem score :
    P.X.value P.H + P.X.value rows.tasks + (1-11*η)*(Position.mass * P.X.value (retained P rows a)) ≤
      P.X.value ((controls T P.r h.layout.radius).solve T h.layout.room.le a).tasks := by
  let C := controls T P.r h.layout.radius
  obtain ⟨s,hs⟩ := h.drawn.walk (C := C) h.owner h.valid
  have hx := C.solve_score T h.layout.room.le a hs (Controls.path_time f) (h.against hd ha)
  rw [h.pay,h.gain] at hx
  exact hx

end Plan
end SAP.Mixed
