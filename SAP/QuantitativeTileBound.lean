/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTileMenu

@[expose] public section

/-!
# Local comparison implies a global bound

On each block the gain applies to small tasks whose first slots are
inside the block. The explicit labels live at the left boundary are
removed from its score, so they are charged exactly once.
-/
namespace SAP.Quantitative.Tile
open Finset Rows
variable {ι : Type} [LinearOrder ι] (X : Instance ι)

def born (s : Finset ι) (l r : ℚ) := s.filter (fun i => l ≤ X.start i ∧ X.start i < r)

def before (s : Finset ι) (l : ℚ) := s.filter (fun i => ¬l ≤ X.start i)

def balance (a : Answer ι) (s : Finset ι) (d l : ℚ) :=
  X.value (tail X a.tasks l) + X.value (tail X s l) / d

structure Local (a u : Answer ι) (s : Finset ι) (d l r : ℚ) : Prop where
  valid : X.Valid u
  keep : ∀ i ∈ crossing X a.tasks l r, i ∈ u.tasks ∧ u.addr i = a.addr i
  extra : ∀ i ∈ u.tasks, i ∈ crossing X a.tasks l r ∨ (l ≤ X.start i ∧ X.stop i ≤ r)
  gain : X.value (crossing X a.tasks l r) + X.value (born X s l r)/d ≤ X.value u.tasks

variable {X} {a u : Answer ι} {s : Finset ι} {d l r : ℚ}

omit [LinearOrder ι] in
theorem Local.sound (h : Local X a u s d l r) (hl : l < r) : Sound X ⟨l,r,u⟩ := by
  refine ⟨hl,h.valid,?_⟩
  intro i hi
  rcases h.extra i hi with he | ⟨ha,hb⟩
  · exact (mem_filter.mp he).2
  · exact ⟨(X.valid i).trans_le hb,ha.trans_lt (X.valid i)⟩

theorem Local.align (h : Local X a u s d l r) (t : ℚ) (ht : t = l ∨ t = r) (hl : l < r) :
    front X u t = front X a t := by
  ext ⟨i,y⟩
  rw [mem_front,mem_front]
  constructor
  · rintro ⟨hi,h₁,h₂,he⟩
    rcases h.extra i hi with hm | ⟨ha,hb⟩
    · exact ⟨(mem_filter.mp hm).1,h₁,h₂,(h.keep i hm).2.symm.trans he⟩
    · rcases ht with rfl|rfl <;> linarith
  · rintro ⟨hi,h₁,h₂,he⟩
    have hh := h.keep i (mem_filter.mpr ⟨hi,by rcases ht with rfl|rfl <;> constructor <;> linarith⟩)
    exact ⟨hh.1,h₁,h₂,hh.2.trans he⟩

omit [LinearOrder ι] in
theorem split_tail (s : Finset ι) (hl : l < r) :
    X.value (born X s l r) + X.value (tail X s r) = X.value (tail X s l) := by
  have he : born X s l r = (tail X s l).filter (fun i => X.start i < r) := by
    ext; simp [born,tail,and_assoc]
  have hf : tail X s r = (tail X s l).filter (fun i => ¬X.start i < r) := by
    ext i
    simp [tail,and_assoc]
    exact fun _ h => hl.le.trans h
  rw [he,hf]
  exact sum_filter_add_sum_filter_not _ _ _

omit [LinearOrder ι] in
theorem split_time (X : Instance ι) (s : Finset ι) (l : ℚ) :
    X.value (tail X s l) + X.value (before X s l) = X.value s :=
  sum_filter_add_sum_filter_not _ _ _

omit [LinearOrder ι] in
theorem Local.decrease (h : Local X a u s d l r) (hl : l < r) :
    balance X a s d l ≤ pay X ⟨l,r,u⟩ + balance X a s d r := by
  have hb : before X u.tasks l = before X (crossing X a.tasks l r) l := by
    ext i
    rw [before,before,mem_filter,mem_filter]
    constructor
    · rintro ⟨hi,hm⟩
      exact ⟨(h.extra i hi).resolve_right (fun e => hm e.1),hm⟩
    · rintro ⟨hi,hm⟩
      exact ⟨(h.keep i hi).1,hm⟩
  have ht : tail X (crossing X a.tasks l r) l = born X a.tasks l r := by
    ext i
    simp only [tail,crossing,born,mem_filter]
    exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.1⟩,fun e =>
      ⟨⟨e.1,e.2.2,e.2.1.trans_lt (X.valid _)⟩,e.2.1⟩⟩
  have h₁ := split_time X u.tasks l
  have h₂ := split_time X (crossing X a.tasks l r) l
  rw [hb] at h₁
  rw [ht] at h₂
  unfold balance
  rw [← split_tail _ hl,← split_tail s hl,add_div]
  change _ ≤ X.value (tail X u.tasks l) + _
  linarith only [h.gain,h₁,h₂]

variable [Fintype ι] {g : Run ι} {k : ℕ}

theorem run_bound
    (cover : ∀ l ∈ ends X, 0 < balance X a s d l → ∃ r ∈ ends X,
      l < r ∧ (crossing X a.tasks l r).card ≤ k ∧
      Local X a (g l r (segment X a l r)) s d l r) :
    X.value a.tasks + X.value s/d ≤ X.value (run X k g).tasks := by
  have hh : Potential X (menu X k g) (ends X) a (balance X a s d) := by
    constructor
    intro l hl hp
    obtain ⟨r,hr,he,hk,hu⟩ := cover l hl hp
    exact ⟨_,menu_mem g hl hr hk (hu.sound he),rfl,hr,hu.align _ (Or.inl rfl) he,
      hu.align _ (Or.inr rfl) he,hu.decrease he⟩
  let l := (ends X).min' (insert_nonempty _ _)
  have tail_eq (v : Finset ι) : tail X v l = v :=
    filter_true_of_mem (fun i _ => min'_le _ _ (mem_insert_of_mem
      (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))))
  have he : balance X a s d l = X.value a.tasks + X.value s/d := by
    rw [balance,tail_eq,tail_eq]
  rw [← he]
  exact hh.bound (menu_sound _ _ _) (min'_mem _ _)

end SAP.Quantitative.Tile
