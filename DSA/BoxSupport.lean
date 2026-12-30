/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxGreedy

@[expose] public section

/-!
# Computing the marked slots and inherited rows

Only slots occupied by the input list can affect a call. Restriction
to this support cannot increase the set of changing inherited labels.
This turns the tests on an infinite time line into interval comparisons.
-/

namespace DSA.Box.Algorithm
open Finset

variable {ι : Type} (X : Instance ι)

def support (xs : List ι) (t : ℚ) : Prop := ∃ i ∈ xs, X.Active i t

def used (A : Finset ι) (xs : List ι) := A.filter fun i =>
  xs.any fun j => decide (X.Meet i j)

def varying (A : Finset ι) (xs : List ι) := (used X A xs).filter fun i =>
  xs.any fun j => decide (X.start j < X.start i ∨ X.stop i < X.stop j)

def markers (A : Finset ι) (xs : List ι) (u : ℚ) :=
  let v := varying X A xs
  (insert u ((v.image X.start) ∪ (v.image X.stop))).sort

theorem used_eq (A : Finset ι) (xs : List ι) : used X A xs = touching X A (support X xs) := by
  ext i
  simp only [used,mem_filter,List.any_eq_true,decide_eq_true_eq,mem_touching,support]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨j,hj,hm⟩
    obtain ⟨t,hi,ha⟩ := X.meet_iff.mp hm
    exact ⟨t,⟨j,hj,ha⟩,hi⟩
  · rintro ⟨t,⟨j,hj,ha⟩,hi⟩
    exact ⟨j,hj,X.meet_of_active hi ha⟩

theorem varying_eq (A : Finset ι) (xs : List ι) :
    varying X A xs = changing X A (support X xs) := by
  ext i
  simp only [varying,used_eq,mem_filter,List.any_eq_true,decide_eq_true_eq,mem_changing]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨j,hj,h|h⟩ hall
    · exact h.not_ge (hall _ ⟨j,hj,X.active_start j⟩).1
    · exact (lt_irrefl _) (hall _ ⟨j,hj,((hall _ ⟨j,hj,X.active_start j⟩).2).le,h⟩).2
  · intro hn
    by_contra he
    apply hn
    rintro t ⟨j,hj,ha⟩
    exact ⟨(le_of_not_gt fun h => he ⟨j,hj,Or.inl h⟩).trans ha.1,
      ha.2.trans_le (le_of_not_gt fun h => he ⟨j,hj,Or.inr h⟩)⟩

theorem markers_eq (A : Finset ι) (xs : List ι) (u : ℚ) :
    markers X A xs u = marks X (support X xs) A u := by simp only [markers,varying_eq,marks]

variable {X} {A : Finset ι} {c : ι → ℕ} {R : ℕ} {xs ys : List ι}

theorem restrict_changes {D : ℚ → Prop} (hin : ∀ i ∈ xs, ∀ t, X.Active i t → D t) :
    changing X A (support X xs) ⊆ changing X A D := by
  intro i hi
  have h (t : ℚ) (ht : support X xs t) : D t := by
    obtain ⟨j,hj,ha⟩ := ht
    exact hin j hj t ha
  obtain ⟨hi,hn⟩ := mem_changing.mp hi
  obtain ⟨hi,t,ht,ha⟩ := mem_touching.mp hi
  exact mem_changing.mpr ⟨mem_touching.mpr ⟨hi,t,h t ht,ha⟩,
    fun hall => hn (fun u hu => hall u (h u hu))⟩

variable [DecidableEq ι]

def extend (X : Instance ι) (A : Finset ι) (c : ι → ℕ) (xs ys : List ι) :=
  let f := color X ((used X A xs).image c) ys
  fun i => if i ∈ ys then f i else c i

theorem extend_spec (hc : Low X R A c) (hd : ∀ i ∈ xs, i ∉ A)
    (hy : ∀ i ∈ ys, i ∈ xs) (hv : (changing X A (support X xs)).card ≤ 2*R)
    (hp : Peak X R ys) :
    Low X R (A ∪ ys.toFinset) (extend X A c xs ys) ∧
      ∀ i ∈ A, extend X A c xs ys i = c i := by
  let old := touching X A (support X xs)
  let f := color X (old.image c) ys
  have hf : Proper X (old.image c) R ys.toFinset f := color_spec _ hp.here_le
  let r := extend X A c xs ys
  have he (i : ι) (hi : i ∈ A) : r i = c i := by
    have hn : i ∉ ys := fun h => hd i (hy i h) hi
    simp [r,extend,hn]
  have hb (i : ι) (hi : i ∈ ys.toFinset) : r i = f i := by
    simp [r,extend,f,old,used_eq,List.mem_toFinset.mp hi]
  have inside (i : ι) (hi : i ∈ ys.toFinset) (t : ℚ) (ha : X.Active i t) :
      support X xs t := ⟨i,hy i (List.mem_toFinset.mp hi),ha⟩
  have cross (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ ys.toFinset) (hm : X.Meet i j) :
      r i ≠ r j := by
    obtain ⟨t,hit,hjt⟩ := X.meet_iff.mp hm
    have ho : i ∈ old := mem_touching.mpr ⟨hi,t,inside j hj _ hjt,hit⟩
    rw [he i hi,hb j hj]
    exact fun e => hf.free j hj (mem_image.mpr ⟨i,ho,e⟩)
  refine ⟨show Low X R _ r from ⟨?_,?_⟩,he⟩
  · intro i hi j hj hij hm
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · rw [he i hi,he j hj]
      exact hc.proper i hi j hj hij hm
    · exact cross i hi j hj hm
    · exact (cross j hj i hi (X.meet_symm hm)).symm
    · rw [hb i hi,hb j hj]
      exact hf.sep i hi j hj hij hm
  · intro i hi t ht
    have hcard := card_le_card (here_mono (X := X)
      (subset_union_left (s₂ := ys.toFinset) (s₁ := A)) t)
    rcases mem_union.mp hi with hi | hi
    · rw [he i hi]
      exact (hc.bound i hi t ht).trans_le (Nat.add_le_add_right hcard _)
    · rw [hb i hi]
      have hlt : f i < old.card + R :=
        (hf.bound i hi).trans_le (Nat.add_le_add_right card_image_le _)
      have hold : old.card ≤ (here X A t).card + (changing X A (support X xs)).card :=
        here_card X A (inside i hi t ht)
      omega

end DSA.Box.Algorithm
