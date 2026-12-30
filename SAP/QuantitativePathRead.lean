/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativePathData
public import Mathlib.Order.WithBot

@[expose] public section

/-!
# Reading a route and its profile tasks

No task can occur at two witness layers. At every layer on which a
task is active, the chosen width covers its entire depth. This gives
ordinary feasible addresses and an exact split of the reward.
-/
namespace SAP.Quantitative.Path.Board
open Finset Cells
variable {ι E σ : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (B : Board T E σ)

structure Witnessed (p : Finset E) (s : Finset ι) (d : ι → ℚ) : Prop where
  allowed : ∀ i ∈ s, B.permit i
  height : ∀ i ∈ s, X.height i ≤ d i
  clear : ∀ i ∈ s, ∀ e ∈ p, B.Active i e → d i ≤ B.limit e
  witness : ∀ i ∈ s, ∃ e ∈ p, B.Active i e ∧ B.limit e = d i
  sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j →
    d i ≤ d j - X.height j ∨ d j ≤ d i - X.height i

variable {B} {p : Finset E} {s : Finset ι} {d : ι → ℚ}

theorem Witnessed.valid (h : B.Witnessed p s d) (hp : B.Route p) :
    X.Fits s (fun i => ((X.capacity-d i:ℚ):ℝ)) := by
  constructor
  · intro i hi
    obtain ⟨e,he,_,hd⟩ := h.witness i hi
    rw [← hd]
    exact Rat.cast_nonneg.mpr (sub_nonneg.mpr (B.cap e (hp.sub he)))
  · intro i hi
    rw [← Rat.cast_add,Rat.cast_le]
    linarith only [h.height i hi]
  · intro i hi j hj ne hm
    rw [← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le]
    rcases h.sep i hi j hj ne hm with he | he
    · right; linarith only [he]
    · left; linarith only [he]

variable [LinearOrder ι] [LinearOrder E]

@[instance_reducible] def choiceOrder : LinearOrder (Choice E ι) := inferInstanceAs (LinearOrder (E ×ₗ WithBot ι))
attribute [local instance] choiceOrder

def listed (x : Choice E ι) : Finset ι := (name x).elim ∅ (fun i => {i})
def labels (u : Finset (Choice E ι)) := u.biUnion listed

def depth (B : Board T E σ) (u : Finset (Choice E ι)) (i : ι) :=
  let t := u.filter (fun x => name x = some i)
  if h : t.Nonempty then B.limit (step (t.min' h)) else 0

def output (B : Board T E σ) (u : Finset (Choice E ι)) : Answer ι :=
  ⟨labels u,fun i => X.capacity - B.depth u i⟩

variable {x y : Choice E ι} {i j : ι} {u : Finset (Choice E ι)}

omit [LinearOrder E] [LinearOrder ι] in
theorem mem_listed : i ∈ listed x ↔ name x = some i := by
  unfold listed
  cases name x <;> simp [eq_comm]

omit [LinearOrder E] in
theorem mem_labels : i ∈ labels u ↔ ∃ x ∈ u, name x = some i := by
  simp only [labels,mem_biUnion,mem_listed]

variable [Fintype ι]

theorem depth_eq (hs : u ⊆ B.pool) (h : Legal B.arc u) (hx : x ∈ u)
    (he : name x = some i) : B.depth u i = B.limit (step x) := by
  let t := u.filter (fun j => name j = some i)
  have hn : t.Nonempty := ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
  have hh := mem_filter.mp (t.min'_mem hn)
  have eq : t.min' hn = x := name_inj hs h hh.1 hx hh.2 he
  change (if h : t.Nonempty then B.limit (step (t.min' h)) else 0) = _
  rw [dite_eq_left hn,eq]

theorem read (hs : u ⊆ B.pool) (h : Legal B.arc u) :
    B.Witnessed (u.image step) (labels u) (B.depth u) := by
  constructor
  · intro i hi
    obtain ⟨x,hx,he⟩ := mem_labels.mp hi
    exact (body (hs hx) he).1.1
  · intro i hi
    obtain ⟨x,hx,he⟩ := mem_labels.mp hi
    rw [depth_eq hs h hx he]
    exact (body (hs hx) he).1.2.2
  · intro i hi e he hm
    obtain ⟨x,hx,hi'⟩ := mem_labels.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    rw [depth_eq hs h hx hi']
    by_cases ne : x = y
    · rw [ne]
    obtain ⟨_,h₁,h₂,_⟩ := body (hs hx) hi'
    have hh := (h x hx y hy ne).fits (by rw [Arc.Hits,h₁,h₂]; exact hm)
    exact hh.trans (sub_le_self _ (by cases name y <;> simp [(X.pos _).le]))
  · intro i hi
    obtain ⟨x,hx,he⟩ := mem_labels.mp hi
    exact ⟨_,mem_image_of_mem step hx,(body (hs hx) he).1.2.1,(depth_eq hs h hx he).symm⟩
  · intro i hi j hj ne hm
    obtain ⟨x,hx,he⟩ := mem_labels.mp hi
    obtain ⟨y,hy,hf⟩ := mem_labels.mp hj
    have hn : x ≠ y := by rintro rfl; exact ne (Option.some.inj (he.symm.trans hf))
    obtain ⟨_,h₁,h₂,h₃⟩ := body (hs hx) he
    obtain ⟨_,k₁,k₂,k₃⟩ := body (hs hy) hf
    have hh := (h x hx y hy hn).sep (by
      rw [Arc.Meet,h₁,h₂,k₁,k₂]; exact (meet_iff T i j).mpr hm)
    rw [h₃,k₃] at hh
    rw [depth_eq hs h hx he,depth_eq hs h hy hf]
    exact hh

theorem pay_eq (hs : u ⊆ B.pool) (h : Legal B.arc u) :
    u.sum B.pay = (u.image step).sum B.reward + X.value (labels u) := by
  rw [pay_sum, sum_image (step_inj h),Instance.value,labels,sum_biUnion]
  · congr 1
    apply sum_congr rfl
    intro x _
    unfold listed
    cases name x <;> simp
  · intro x hx y hy hn
    exact disjoint_left.mpr (fun _ hi hj =>
      hn (name_inj hs h hx hy (mem_listed.mp hi) (mem_listed.mp hj)))
where
  pay_sum : u.sum B.pay =
      (∑ x ∈ u, B.reward (step x)) + ∑ x ∈ u, (name x).elim 0 X.profit :=
    sum_add_distrib

end SAP.Quantitative.Path.Board
