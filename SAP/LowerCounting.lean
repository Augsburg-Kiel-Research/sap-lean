/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerZones

@[expose] public section

/-! # Counting selected jobs in one region at one slot -/

namespace SAP.Lower.Gadget
open Finset

variable {n m P : ℕ} (G : Gadget n m P)

def picks {α : Type} [Fintype α] (s : Finset (Job n m P)) (j : α → Job n m P) :=
  univ.filter fun i => j i ∈ s

def rewards (s : Finset (Job n m P)) :=
  picks s (fun i : Fin m × Fin 3 => .reward i.1 i.2)

def labels (s : Finset (Job n m P)) (j : Fin n → Job n m P) := (picks s j).image label

theorem mem_pick {α : Type} [Fintype α] {s : Finset (Job n m P)}
    {j : α → Job n m P} {i : α} : i ∈ picks s j ↔ j i ∈ s := by simp [picks]

theorem labels_le {s : Finset (Job n m P)} {j : Fin n → Job n m P} {i : ℕ}
    (hi : i ∈ labels s j) : i ∈ Icc 1 n := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  simp only [mem_Icc,label]; omega

theorem labels_card (s : Finset (Job n m P)) (j : Fin n → Job n m P) :
    (labels s j).card = (picks s j).card := card_image_of_injective _ label_inj

theorem sum_picks {M : Type} [AddCommMonoid M] (s : Finset (Job n m P))
    (hs : ∀ j ∈ s, useful j = true) (w : Job n m P → M) :
    s.sum w = (∑ i ∈ picks s .g, w (.g i)) + (∑ i ∈ picks s .h, w (.h i)) +
      (∑ i ∈ picks s .a, w (.a i)) + (∑ i ∈ rewards s, w (.reward i.1 i.2)) +
      (∑ i ∈ picks s .early, w (.early i)) + (∑ i ∈ picks s .late, w (.late i)) := by
  have he : s.sum w = ∑ j, (if j ∈ s ∧ useful j = true then w j else 0) := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x; simp; exact hs x
  rw [he,sum_jobs]
  simp [picks,rewards,useful,sum_filter,Fintype.sum_prod_type,add_assoc]

def amount : Job n m P → ℕ
  | .early _ | .late _ => G.D
  | _ => 1

def short (n m P : ℕ) : Finset (Job n m P) := univ.image Job.a

theorem shortage {j : Job n m P} (hu : useful j = true) :
    (G.amount j : ℚ) ≤ G.height j + if j ∈ short n m P then 3*n*delta n else 0 := by
  obtain ⟨_,_,hz,_,hp,_⟩ := widths G.positive
  cases j with
  | a i =>
      have hr := G.last (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
      simpa [amount,height,short] using replacement_shortfall G.positive
        (hr.trans (by have := G.four;omega))
  | g i | h i =>
      simp [amount,height,short,initial]
      positivity
  | reward k i =>
      simp [amount,height,short,payHeight,base]
      linarith [show 0 ≤ ((k.val : ℚ)+1)*zeta n by positivity,
        show 0 ≤ 2*(n : ℚ)*delta n by positivity]
  | early i | late i => simp [amount,height,short]
  | _ => contradiction

theorem sum_amount {s : Finset (Job n m P)} (hs : ∀ j ∈ s, useful j = true) :
    s.sum G.amount = (labels s .g).card+(labels s .h).card+(labels s .a).card+
      (rewards s).card + (picks s .early).card*G.D + (picks s .late).card*G.D := by
  rw [sum_picks _ hs]
  simp [amount,labels_card]

theorem sum_height {s : Finset (Job n m P)} (hs : ∀ j ∈ s, useful j = true) :
    s.sum G.height = (labels s .g).sum (initial n)+(labels s .h).sum (initial n)+
      (labels s .a).sum (replacement n G.rank)+
      (∑ i ∈ rewards s, payHeight n (label i.1)) +
      (picks s .early).card*(G.D : ℚ)+(picks s .late).card*(G.D : ℚ) := by
  rw [sum_picks _ hs]
  simp only [height, labels, sum_image label_inj.injOn, label, sum_const, nsmul_eq_mul]

theorem sum_profit {s : Finset (Job n m P)} (hs : ∀ j ∈ s, useful j = true) :
    G.raw.value s = (labels s .g).card+(labels s .h).card+(labels s .a).card+
      (rewards s).card + (picks s .early).card*((G.D : ℚ)-1+slope*G.D/2) +
      (picks s .late).card*(-1+slope*G.D/2) := by
  change s.sum G.profit = _
  rw [sum_picks _ hs]
  simp [profit,labels_card]

namespace Positioned

variable {G : Gadget n m P} (A : Positioned G) (a : A.cuts)

theorem elig {j : Job n m P} (hj : j ∈ A.localJobs a) : j ∈ A.s ∧ useful j = true :=
  mem_filter.mp (mem_filter.mp hj).1

theorem volume {t : Finset (Job n m P)} (ht : t ⊆ A.localJobs a)
    (k : ℕ) (hk : ∀ j ∈ t, start j ≤ k ∧ k < G.stop j) :
    t.sum G.amount ≤ 2*(A.cells a).card ∧ t.sum G.height ≤ gapWidth n (A.cells a) := by
  have hs : (A.cells a).card ≤ n :=
    (card_le_card (A.cells_subset a)).trans (by rw [Nat.card_Icc];omega)
  have hi (i) (hi : i ∈ A.cells a) := (mem_Icc.mp (A.cells_subset a hi)).2
  have hsub : t ⊆ A.s := fun _ h => (A.elig a (ht h)).1
  have hlive (j) (hj : j ∈ t) : G.raw.Active j k :=
    ⟨Nat.cast_le.mpr (hk j hj).1,Nat.cast_lt.mpr (hk j hj).2⟩
  have hlo (j) (hj : j ∈ t) := (A.bounds a (ht hj)).1
  have hup (j) (hj : j ∈ t) := (A.bounds a (ht hj)).2
  have hshort : (short n m P).card ≤ n := card_image_le.trans (by simp)
  have hw := (gap_width_bound G.positive hs hi).1
  exact ⟨slot_count G.positive hs hi A.frame.fit hsub hlive hlo hup hshort
      (fun j hj => G.shortage (A.elig a (ht hj)).2),
    slot_volume A.frame.fit hsub hlive hw hlo hup⟩

end Positioned
end SAP.Lower.Gadget
