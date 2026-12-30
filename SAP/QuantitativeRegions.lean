/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Dissection
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Dissection by two transitive boundary conditions

A pivot of minimum priority divides all compatible candidates into
two separated parts. A boundary on either side can be replaced by a
nearer pivot. These conditions give a quadratic table of regions and
at most one rule per available candidate.
-/
namespace SAP.Quantitative

open Finset Dissection
variable {ι : Type}

structure Separator (ι : Type) where
  before : ι → ι → Prop
  after : ι → ι → Prop
  ok : ι → ι → Prop
  priority : ι → ℚ
  beforeDec : DecidableRel before
  afterDec : DecidableRel after
  symm : ∀ i j, ok i j → ok j i
  beforeTrans : ∀ {i j k}, before i j → before j k → before i k
  afterTrans : ∀ {i j k}, after i j → after j k → after i k
  beforeClear : ∀ {i j}, before i j → i ≠ j ∧ ok i j
  afterClear : ∀ {i j}, after i j → i ≠ j ∧ ok i j
  apart : ∀ {i j k}, before i j → after i k → j ≠ k ∧ ok j k
  partition : ∀ {i j}, ok i j → priority i ≤ priority j → before i j ∨ after i j

attribute [instance] Separator.beforeDec Separator.afterDec

namespace Separator

variable (P : Separator ι)
section
variable [DecidableEq ι] {i : ι}

def split (A : Region ι) (i : ι) : Rule ι :=
  ⟨{i},{A.filter (P.before i), A.filter (P.after i)}⟩

theorem split_sound {A : Region ι} (hi : i ∈ A) :
    Sound (P.ok) A (split P A i) := by
  constructor
  · exact singleton_subset_iff.mpr hi
  · intro j hj k hk hn
    exact (hn ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)).elim
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact filter_subset _ _
    · rw [mem_singleton.mp hB]; exact filter_subset _ _
  · intro B hB j hj k hk
    rw [mem_singleton.mp hj]
    rcases mem_insert.mp hB with rfl | hB
    · exact P.beforeClear (mem_filter.mp hk).2
    · rw [mem_singleton.mp hB] at hk; exact P.afterClear (mem_filter.mp hk).2
  · intro B hB C hC ne j hj k hk
    simp only [split,mem_insert,mem_singleton] at hB hC
    rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
    · exact (ne rfl).elim
    · exact P.apart (mem_filter.mp hj).2 (mem_filter.mp hk).2
    · have h := P.apart (mem_filter.mp hk).2 (mem_filter.mp hj).2
      exact ⟨h.1.symm,P.symm _ _ h.2⟩
    · exact (ne rfl).elim

end

variable [LinearOrder ι]

def low (l : Option ι) (j : ι) := l.elim True (fun i => P.after i j)
def high (r : Option ι) (j : ι) := r.elim True (fun i => P.before i j)

instance (l : Option ι) (j : ι) : Decidable (low P l j) := by
  cases l <;> simp only [low,Option.elim] <;> infer_instance
instance (r : Option ι) (j : ι) : Decidable (high P r j) := by
  cases r <;> simp only [high,Option.elim] <;> infer_instance

def area (s : Finset ι) (l r : Option ι) :=
  s.filter (fun j => low P l j ∧ high P r j)

def indices (s : Finset ι) := none :: (s.sort (· ≤ ·)).map some

def regions (s : Finset ι) : List (Region ι) :=
  (indices s).flatMap fun l => (indices s).map (area P s l)

def branches (A : Region ι) := (A.sort (· ≤ ·)).map (split P A)

theorem sizes (s : Finset ι) (A : Region ι) :
    (regions P s).length = (s.card+1)^2 ∧ (branches P A).length = A.card := by
  have he : (indices s).length = s.card + 1 := by simp [indices]
  simp only [branches,regions,List.length_flatMap,List.length_map,length_sort,
    List.map_const',List.sum_replicate_nat,he,pow_two, and_self]

theorem root (s : Finset ι) : s ∈ regions P s := by
  have he : area P s none none = s := filter_true_of_mem (fun _ _ => ⟨trivial,trivial⟩)
  exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨_,List.mem_cons_self,he⟩⟩

omit [LinearOrder ι] in
theorem left {l r : Option ι} {s : Finset ι} {i : ι} (hi : i ∈ area P s l r) :
    (area P s l r).filter (P.before i) = area P s l (some i) := by
  ext j
  simp only [area,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
  · rintro ⟨hj,hl,hb⟩
    refine ⟨⟨hj,hl,?_⟩,hb⟩
    cases r with
    | none => exact trivial
    | some r => exact P.beforeTrans (mem_filter.mp hi).2.2 hb

omit [LinearOrder ι] in
theorem right {l r : Option ι} {s : Finset ι} {i : ι} (hi : i ∈ area P s l r) :
    (area P s l r).filter (P.after i) = area P s (some i) r := by
  ext j
  simp only [area,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2,h.1.2.2⟩
  · rintro ⟨hj,ha,hr⟩
    refine ⟨⟨hj,?_,hr⟩,ha⟩
    cases l with
    | none => exact trivial
    | some l => exact P.afterTrans (mem_filter.mp hi).2.1 ha

theorem system (s : Finset ι) :
    System (P.ok) (regions P s) (branches P) := by
  refine ⟨P.symm,?_,?_⟩
  · intro A _ b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact split_sound P (mem_sort _ |>.mp hi)
  intro A hA b hb B hB
  obtain ⟨l,hl,hA⟩ := List.mem_flatMap.mp hA
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hA
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  have hm := mem_sort _ |>.mp hi
  have he : some i ∈ indices s :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,mem_sort _ |>.mpr (mem_filter.mp hm).1,rfl⟩)
  simp only [split,mem_insert,mem_singleton] at hB
  rcases hB with rfl | rfl
  · exact List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨_,he,(left P hm).symm⟩⟩
  · exact List.mem_flatMap.mpr ⟨_,he,List.mem_map.mpr ⟨r,hr,(right P hm).symm⟩⟩

theorem derive {u A : Finset ι} (hu : u ⊆ A) (hv : Legal (P.ok) u) :
    Derives (branches P) A u := by
  induction u using Finset.strongInductionOn generalizing A with
  | _ u ih =>
    by_cases hn : u.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_min_image u (P.priority) hn
      let f (B : Region ι) := u ∩ B
      let b := split P A i
      have hb : b ∈ branches P A := List.mem_map.mpr ⟨i,mem_sort _ |>.mpr (hu hi),rfl⟩
      have hs := split_sound P (hu hi)
      have hd : ∀ B ∈ b.children, Derives (branches P) B (f B) := by
        intro B hB
        have hne : i ∉ B := fun h =>
          (hs.clear B hB _ (mem_singleton_self i) _ h).1 rfl
        have sub : f B ⊆ u := inter_subset_left
        apply ih _ ((ssubset_iff_of_subset sub).mpr
          ⟨i,hi,fun h => hne (mem_inter.mp h).2⟩) inter_subset_right
        exact fun j hj k hk => hv j (sub hj) k (sub hk)
      have he : Dissection.join b f = u := by
        ext j
        constructor
        · intro hj
          rcases mem_union.mp hj with h | h
          · rwa [mem_singleton.mp h]
          obtain ⟨B,_,h⟩ := mem_biUnion.mp h
          exact (mem_inter.mp h).1
        intro hj
        by_cases eq : i = j
        · exact mem_union_left _ (mem_singleton.mpr eq.symm)
        apply mem_union_right
        apply mem_biUnion.mpr
        rcases P.partition (hv i hi j hj eq) (hm j hj) with h | h
        · exact ⟨_,mem_insert_self _ _,mem_inter.mpr ⟨hj,mem_filter.mpr ⟨hu hj,h⟩⟩⟩
        · exact ⟨_,mem_insert_of_mem (mem_singleton_self _),
            mem_inter.mpr ⟨hj,mem_filter.mpr ⟨hu hj,h⟩⟩⟩
      exact he ▸ Derives.branch hb f hd
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact Derives.empty _

variable (w : ι → ℚ)

def choose (s : Finset ι) := Dissection.solve w (regions P s) (branches P) s.card s

theorem choose_spec (s : Finset ι) :
    choose P w s ⊆ s ∧ Legal (P.ok) (choose P w s) ∧
    ∀ u ⊆ s, Legal (P.ok) u → u.sum w ≤ (choose P w s).sum w := by
  have sys := system P s
  have h := root P s
  obtain ⟨h₁,h₂⟩ := safe w sys s.card h
  exact ⟨h₁,h₂,fun _ hu hv =>
    complete w sys h (derive P hu hv) _ le_rfl⟩

end Separator
end SAP.Quantitative
