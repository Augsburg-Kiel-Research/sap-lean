/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBands

@[expose] public section

/-!
# One independent cell trial per nonempty class

The input consists of the original rows for computing the widths, the
actual stacked explicit rectangles, and a time schedule. A comparison
meeting the spread condition can assign unit mass to all eligible tasks.
-/
namespace SAP.Quantitative.Rows.Bands
open Finset Tiny Cells Cells.Fixed

variable {ι : Type} [LinearOrder ι] (X : Instance ι) (rows a : Answer ι) (s : Finset ι)

def Eligible (n : ℤ) (i : ι) :=
  bucket X rows i = n ∧ i ∉ a.tasks ∧
  ∀ j ∈ a.tasks, X.Meet i j → a.addr j + X.height j ≤ lo X n

instance (n : ℤ) (i : ι) : Decidable (Eligible X rows a n i) := by
  unfold Eligible; infer_instance

def permit (n : ℤ) (i : ι) (_ : Fin 1) := decide (Eligible X rows a n i)

def mass (n : ℤ) (i : ι) (_ : Fin 1) :=
  if i ∈ s ∧ bucket X rows i = n then (1:ℚ) else 0

def Offered : Prop :=
  Disjoint a.tasks s ∧ ∀ i ∈ s, ∀ j ∈ a.tasks, X.Meet i j →
    a.addr j + X.height j ≤ X.capacity - width X rows i

variable {X rows a s} {i : ι} {n : ℤ}

theorem mass_pos {c : Fin 1} :
    0 < mass X rows s n i c ↔ i ∈ s ∧ bucket X rows i = n := by
  unfold mass
  split <;> simp_all

omit [LinearOrder ι] in
theorem Offered.restrict (h : Offered X rows a s) {t : Finset ι} (ht : t ⊆ s) :
    Offered X rows a t := ⟨h.1.mono_right ht,fun i hi => h.2 i (ht hi)⟩

theorem Spread.allowed (h : Spread X rows s) (ho : Offered X rows a s) (n : ℤ) :
    ∀ i c, 0 < mass X rows s n i c → permit X rows a n i c = true := by
  intro i c hi
  obtain ⟨hi',he⟩ := mass_pos.mp hi
  apply decide_eq_true
  refine ⟨he,disjoint_right.mp ho.1 hi',?_⟩
  intro j hj hm
  rw [lo,← he]
  exact (ho.2 i hi' j hj hm).trans (sub_le_sub_left (bracket (h.pos hi')).1 _)

theorem size_pos (n : ℤ) : 0 < size n := half_pos (Tiny.positive n)

variable [Fintype ι]

theorem Spread.fractional (h : Spread X rows s) (n : ℤ) :
    Fractional X (fun _ => size n) (ε/32) (mass X rows s n) := by
  refine ⟨fun _ => size_pos n,?_,?_,?_,?_⟩
  · intro i _
    unfold mass
    split <;> norm_num
  · intro i
    simp only [Fin.sum_univ_one,mass]
    split <;> norm_num
  · intro i c hi
    obtain ⟨hi',he⟩ := mass_pos.mp hi
    exact h.tiny hi' he
  · intro c t
    apply le_trans _ (h.fills n t)
    rw [sum_filter]
    calc
      _ = ∑ i ∈ s, mass X rows s n i c * demand X t i := by
        symm
        exact sum_subset (subset_univ _) (fun i _ hi => by simp [mass,hi])
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        by_cases he : bucket X rows i = n <;> simp [mass,hi,he,demand]

theorem mass_value (X : Instance ι) (rows : Answer ι) (s : Finset ι) (n : ℤ) :
    fractionalValue X (mass X rows s n) = X.value (s.filter fun i => bucket X rows i = n) := by
  simp only [fractionalValue,Fin.sum_univ_one,Instance.value,sum_filter]
  calc
    _ = ∑ i ∈ s, X.profit i * mass X rows s n i 0 := by
      symm
      exact sum_subset (subset_univ _) (fun i _ hi => by simp [mass,hi])
    _ = _ := sum_congr rfl fun i hi => by simp [mass,hi]

variable {m : ℕ} (T : Schedule X m)

def chosen (rows a : Answer ι) (n : ℤ) :=
  (setup T (fun _ => size n) (permit X rows a n) (fun _ => size_pos n)
    ε (by norm_num [ε]) (by norm_num [ε])).best.answer

theorem selected (rows a : Answer ι) (tag : ι ↪ ℕ) (hn : n ∈ levels X rows) :
    (∃ y : ι → ℚ, X.Fits (chosen T rows a n) (fun i => (y i:ℝ)) ∧
      ∀ i ∈ chosen T rows a n, Eligible X rows a n i ∧
        lo X n ≤ y i ∧ y i + X.height i ≤ lo X n + size n) ∧
    ∀ s, Spread X rows s → Offered X rows a s →
      (1-ε)*X.value (s.filter fun i => bucket X rows i = n) ≤ X.value (chosen T rows a n) := by
  obtain ⟨⟨y,hy,hfree,_⟩,hv⟩ := fixed_path T (fun _ => lo X n) (fun _ => size n)
    (permit X rows a n) (fun _ => size_pos n) ε (by norm_num [ε]) (by norm_num [ε]) tag
    (fun _ => floor X rows hn) (fun _ => ceiling X n)
    (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
  refine ⟨⟨y,hy,?_⟩,?_⟩
  · intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
    obtain ⟨h₁,h₂⟩ := hfree i c hc
    exact ⟨of_decide_eq_true h₁,h₂⟩
  · intro s hs ho
    rw [← mass_value X rows s n]
    exact hv _ (hs.fractional n) (hs.allowed ho n)

end SAP.Quantitative.Rows.Bands
