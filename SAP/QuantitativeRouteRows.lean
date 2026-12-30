/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRowEdges

@[expose] public section

/-!
# From a complete route to explicit placements

The boundary equality propagates each address for the full lifetime
of a selected task. A name is paid at its first slot and has the same
address at every later slot where it is live.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells
variable {ι : Type} [LinearOrder ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {ok : ι → Bool} {items : Finset (Item ι)} {levels : Finset ℚ}
    {p : Finset (Edge ι)} {e f : Edge ι} {x y : Item ι}

def allItems (p : Finset (Edge ι)) := p.biUnion live

def atName (p : Finset (Edge ι)) (i : ι) :=
  let v := (allItems p).filter (fun x => idOf x = i)
  if h : v.Nonempty then addr (v.min' h) else 0

def explicit (p : Finset (Edge ι)) : Answer ι :=
  ⟨(allItems p).image idOf,atName p⟩

theorem across (hp : (board T ok items levels).Route p) (he : e ∈ p) (hf : f ∈ p)
    (ht : time e ≤ time f) (hl : T.first (idOf x) ≤ time e)
    (hu : time f ≤ T.last (idOf x)) : x ∈ live e ↔ x ∈ live f := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n generalizing f with
  | zero =>
    have eq : f = e := hp.inj hf he (hn.trans (Nat.add_zero _))
    rw [eq]
  | succ n ih =>
    obtain ⟨a,ha,eh⟩ := layer hp (t := time e+n) (by have := (checked hp hf).1; omega)
    rw [ih ha (by omega) eh]
    have h := joint (x := x) hp ha hf (by omega)
    rwa [and_iff_left (by omega : time a < T.last (idOf x)),
      and_iff_left (by omega : T.first (idOf x) < time f)] at h

theorem persists (hp : (board T ok items levels).Route p) (hx : x ∈ allItems p)
    (he : e ∈ p) (hl : T.first (idOf x) ≤ time e) (hu : time e ≤ T.last (idOf x)) :
    x ∈ live e := by
  obtain ⟨f,hf,hm⟩ := mem_biUnion.mp hx
  obtain ⟨_,h₁,h₂,_⟩ := (checked hp hf).2.2.2.1 _ hm
  rcases le_total (time e) (time f) with h | h
  · exact (across hp he hf h hl h₂).mpr hm
  · exact (across hp hf he h h₁ hu).mp hm

theorem unique (hp : (board T ok items levels).Route p) :
    Set.InjOn (idOf : Item ι → ι) (allItems p) := by
  intro x hx y hy eq
  obtain ⟨e,he,ht⟩ := layer hp ((T.length (idOf x)).trans_lt (T.ends _))
  have hm := persists hp hx he ht.ge (ht.trans_le (T.length _))
  have hn := persists hp hy he (by rw [ht,eq]) (by rw [ht,eq]; exact T.length _)
  exact by_contra (fun ne => ((checked hp he).2.2.2.2 _ hm _ hn ne).1 eq)

theorem atName_eq (hp : (board T ok items levels).Route p) (hx : x ∈ allItems p) :
    (explicit p).addr (idOf x) = addr x := by
  let v := (allItems p).filter (fun y => idOf y = idOf x)
  have hn : v.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hh := mem_filter.mp (v.min'_mem hn)
  have he := unique hp hh.1 hx hh.2
  change (if h : v.Nonempty then addr (v.min' h) else 0) = _
  rw [dite_eq_left hn,he]

theorem live_limits (hp : (board T ok items levels).Route p) (hx : x ∈ allItems p) :
    ok (idOf x) = false ∧ 0 ≤ addr x ∧ addr x + X.height (idOf x) ≤ X.capacity := by
  obtain ⟨f,hf,hm⟩ := mem_biUnion.mp hx
  have hh := (checked hp hf).2.2
  obtain ⟨h₁,_,_,h₂,h₃⟩ := hh.2.1 _ hm
  exact ⟨h₁,h₂,h₃.trans (sub_le_self _ hh.1)⟩

omit [LinearOrder ι] in
theorem together (T : Schedule X m) {i j : ι} (hm : X.Meet i j) :
    ∃ t < m, (T.first i ≤ t ∧ t ≤ T.last i) ∧ (T.first j ≤ t ∧ t ≤ T.last j) := by
  obtain ⟨h₁,h₂⟩ := (Path.Board.meet_iff T i j).mpr hm
  have ht := max_le (T.length i) h₂
  exact ⟨_,ht.trans_lt (T.ends i),⟨le_max_left _ _,ht⟩,le_max_right _ _,max_le h₁ (T.length j)⟩

theorem explicit_valid (hp : (board T ok items levels).Route p) : X.Valid (explicit p) := by
  constructor
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [atName_eq hp hx]
    exact Rat.cast_nonneg.mpr (live_limits hp hx).2.1
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [atName_eq hp hx,← Rat.cast_add,Rat.cast_le]
    exact (live_limits hp hx).2.2
  · intro i hi j hj ne hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨t,ht,ia,ja⟩ := together T hm
    obtain ⟨e,he,rfl⟩ := layer hp ht
    have hg := (checked hp he).2.2.2.2 x (persists hp hx he ia.1 ia.2)
      y (persists hp hy he ja.1 ja.2) (fun h => ne (by rw [h]))
    rw [atName_eq hp hx,atName_eq hp hy,← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le]
    exact hg.2

theorem explicit_reward (hp : (board T ok items levels).Route p) :
    X.value (explicit p).tasks = p.sum (reward T) := by
  have he : allItems p = p.biUnion (new T) := by
    ext x; constructor
    · intro hx
      obtain ⟨e,he,ht⟩ := layer hp ((T.length (idOf x)).trans_lt (T.ends _))
      exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr
        ⟨persists hp hx he ht.ge (ht.trans_le (T.length _)),ht.symm⟩⟩
    · intro hx
      obtain ⟨e,he,hm⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨e,he,(mem_filter.mp hm).1⟩
  rw [Instance.value,explicit,sum_image (unique hp),he,sum_biUnion]
  · rfl
  · intro e he f hf ne
    exact disjoint_left.mpr (fun _ hx hy => ne (hp.inj he hf
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)))

end SAP.Quantitative.Path.Sweep
