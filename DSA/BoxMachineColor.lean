/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

@[expose] public section

/-!
# Interval coloring on list records

An input row is tagged with a natural number to distinguish identical
requests. The output table records each chosen row number exactly as in
the executable coloring used by the small-request algorithm.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM DSA.Box.Algorithm

abbrev Item := Row × ℕ
abbrev Entry := Item × ℕ
abbrev Input := List ℕ × List Item

def itemCode := encProd rowCode encUnary
def entryCode := encProd itemCode encUnary
def inputCode := encProd (encList encUnary) (encList itemCode)

def available (l : List ℕ) :=
  ((List.range (l.length+1)).filter (fun i => !decide (i ∈ l))).headD 0

theorem available_eq (l : List ℕ) : available l = fresh l.toFinset := by
  let ys := (List.range (l.length+1)).filter (fun i => !decide (i ∈ l))
  have hs : ys.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  have hf : fresh l.toFinset ∈ ys := by
    have hn : fresh l.toFinset ∉ l := fun h => fresh_free _ (List.mem_toFinset.mpr h)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.lt_succ_of_le ((fresh_le _).trans (List.toFinset_card_le _))),by simp [hn]⟩
  have hh : ys.headD 0 ∈ ys ∧ ys.headD 0 ≤ fresh l.toFinset := by
    generalize hy : ys = zs at hs hf ⊢
    cases zs with
    | nil => contradiction
    | cons i ys =>
      refine ⟨List.mem_cons_self ..,?_⟩
      rcases List.mem_cons.mp hf with h | h
      · exact le_of_eq h.symm
      · exact (List.pairwise_cons.mp hs).1 _ h
  refine le_antisymm hh.2 ?_
  have hnot := (List.mem_filter.mp hh.1).2
  simp only [Bool.not_eq_true',decide_eq_false_iff_not] at hnot
  have hu := hh.2.trans (fresh_le _)
  exact Finset.min'_le _ (ys.headD 0) (Finset.mem_sdiff.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu),fun h => hnot (List.mem_toFinset.mp h)⟩)

def present (t : ℚ) (e : Entry) :=
  decide (e.1.1.1 ≤ t) && decide (t < e.1.1.2.1)

def occupied (t : ℚ) (a : List Entry) := (a.filter (present t)).map Prod.snd

def update (f : List ℕ) (a : List Entry) (i : Item) :=
  if i ∈ a.map Prod.fst then a else (i,available (f ++ occupied i.1.1 a)) :: a

def sorted (xs : List Item) := xs.mergeSort fun i j => decide (j.1.1 ≤ i.1.1)

def draw (p : Input) := (sorted p.2).reverse.foldl (update p.1) []

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ)

def item (i : ι) : Item := ((X.start i,X.stop i,X.height i),tag i)

def records (xs : List ι) (c : ι → ℕ) (a : List Entry) :=
  ∀ p, p ∈ a ↔ ∃ i ∈ xs, p = (item X tag i,c i)

variable {X tag} {xs : List ι} {c : ι → ℕ} {a : List Entry}

theorem seen (h : records X tag xs c a) (i : ι) :
    item X tag i ∈ a.map Prod.fst ↔ i ∈ xs := by
  constructor
  · intro hm
    obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
    obtain ⟨j,hj,rfl⟩ := (h p).mp hp
    exact (tag.injective (congrArg Prod.snd he)) ▸ hj
  · intro hi
    exact List.mem_map.mpr ⟨_,(h _).mpr ⟨i,hi,rfl⟩,rfl⟩

variable [DecidableEq ι]

theorem occupied_eq (h : records X tag xs c a) (t : ℚ) :
    (occupied t a).toFinset = (Box.here X xs.toFinset t).image c := by
  ext j
  simp only [occupied,List.mem_toFinset,List.mem_map,List.mem_filter,Finset.mem_image,
    Box.here,Finset.mem_filter]
  constructor
  · rintro ⟨p,⟨hp,ha⟩,he⟩
    obtain ⟨i,hi,rfl⟩ := (h p).mp hp
    exact ⟨i,⟨hi,(and_congr decide_eq_true_iff decide_eq_true_iff).mp (Bool.and_eq_true _ _ |>.mp ha)⟩,he⟩
  · rintro ⟨i,⟨hi,ha⟩,rfl⟩
    exact ⟨_,⟨(h _).mpr ⟨i,hi,rfl⟩,(Bool.and_eq_true _ _).mpr ⟨decide_eq_true ha.1,decide_eq_true ha.2⟩⟩,rfl⟩

theorem records_paint (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι) (f : List ℕ) :
    records X tag xs (paint X f.toFinset xs)
      ((xs.map (item X tag)).foldr (fun i a => update f a i) []) := by
  induction xs with
  | nil => simp [records]
  | cons i xs ih =>
    let a := (xs.map (item X tag)).foldr (fun i a => update f a i) []
    let c := paint X f.toFinset xs
    rw [List.map_cons,List.foldr_cons,update,paint]
    by_cases hi : i ∈ xs
    · rw [ite_eq_left ((seen ih i).mpr hi),ite_eq_left hi]
      intro p
      rw [ih p]
      simp only [List.mem_cons]
      exact ⟨fun ⟨j,hj,he⟩ => ⟨j,Or.inr hj,he⟩,fun ⟨j,hj,he⟩ =>
        ⟨j,hj.elim (fun h => h.symm ▸ hi) id,he⟩⟩
    rw [ite_eq_right (mt (seen ih i).mp hi),ite_eq_right hi]
    let r := fresh (f.toFinset ∪ (Box.here X xs.toFinset (X.start i)).image c)
    have he : available (f ++ occupied (item X tag i).1.1 a) = r := by
      rw [available_eq,List.toFinset_append,occupied_eq ih]
      rfl
    intro p
    rw [List.mem_cons,he,ih p]
    constructor
    · rintro (he'|⟨j,hj,he'⟩)
      · exact ⟨i,List.mem_cons_self ..,by simpa [r,c] using he'⟩
      · have hn : j ≠ i := fun h => hi (h ▸ hj)
        exact ⟨j,List.mem_cons_of_mem _ hj,by simpa [hn] using he'⟩
    · rintro ⟨j,hj,he'⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · left; simpa [r,c] using he'
      · have hn : j ≠ i := fun h => hi (h ▸ hj)
        exact Or.inr ⟨j,hj,by simpa [hn] using he'⟩

theorem draw_spec (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι) (f : List ℕ) :
    records X tag xs (color X f.toFinset xs) (draw (f,xs.map (item X tag))) := by
  let ord := fun i j => decide (X.start j ≤ X.start i)
  have he : (xs.mergeSort ord).map (item X tag) = sorted (xs.map (item X tag)) :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  have h := records_paint X tag (xs.mergeSort ord) f
  rw [he,List.foldr_eq_foldl_reverse] at h
  intro p
  exact (h p).trans (by simp only [List.mem_mergeSort]; rfl)

end DSA.Machine.Boxing
