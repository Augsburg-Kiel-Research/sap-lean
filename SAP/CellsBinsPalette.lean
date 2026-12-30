/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBinsMass

@[expose] public section

/-! Block eight dyadic levels into one index of the common shift.
The buffer contains more than the 905 levels needed on the lower
side of a scale and leaves the upper cells below every new clearance. -/
namespace SAP.Quantitative.Saturation.Palette
set_option exponentiation.threshold 2048
open Finset Tiny Cells Cutoff

def rank (a : ℕ) (s : ℚ) := group a (level s / 8)
def levels (a : ℕ) (g : ℤ) := Ico (8*first a g-905) (8*first a (g+1)-2446)
def palette (r : ℚ) (a : ℕ) (g : ℤ) : Finset Cell :=
  (univ ×ˢ (levels a g ×ˢ (univ : Finset (Fin (mesh.n+1))))).filter
    fun p => mesh.right p.2 ≤ r

variable {a : ℕ} {g g' : ℤ} {r : ℚ} {p q : Cell}

theorem member : p ∈ palette r a g ↔ p.2.1 ∈ levels a g ∧ mesh.right p.2 ≤ r := by
  simp [palette]

theorem size (r : ℚ) (a : ℕ) (g : ℤ) :
    (palette r a g).card ≤ 2 * (2448*n * (mesh.n+1)) := by
  have he : (levels a g).card ≤ 2448*n := by
    rw [levels,Int.card_Ico,first,first,mul_add (n:ℤ),mul_one]
    omega
  apply (card_filter_le _ _).trans
  rw [card_product,card_product,card_univ,card_univ,Fintype.card_bool,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)

theorem disjoint (h : g < g') (hp : p ∈ palette r a g) (hq : q ∈ palette r a g') :
    mesh.right p.2 ≤ mesh.left q.2 := by
  have hu := (mem_Ico.mp (member.mp hp).1).2
  have hl := (mem_Ico.mp (member.mp hq).1).1
  have := first_mono a (show g+1 ≤ g' by omega)
  exact mesh.order p.2 q.2 (.inl (by omega))


theorem listed {s : ℚ} (ha : a ∈ range n) (hs : 0 < s) (h : omitted (level s / 8) ≠ a)
    (lo : mesh.γ^2*(2*s)/32 ≤ pow2 p.2.1) (hi : pow2 p.2.1 ≤ 2*s)
    (hfit : mesh.right p.2 ≤ r) : p ∈ palette r a (rank a s) := by
  obtain ⟨hl,hu⟩ := bracket hs
  have he : pow2 (level s - 905) = pow2 (level s)*mesh.γ^2/32 := by
    rw [pow2,zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0)]
    change pow2 (level s) / (2:ℚ)^(905:ℤ) = _
    rw [show (2:ℚ)^(905:ℤ) = 2^905 from zpow_natCast _ 905]
    norm_num [mesh]
    ring
  have h₀ : level s - 905 ≤ p.2.1 := by
    apply mono.le_iff_le.mp
    rw [he]
    linarith only [lo,mul_le_mul_of_nonneg_right hl (sq_nonneg mesh.γ),
      mul_pos (pow_pos mesh.pos 2) hs]
  have h₁ : p.2.1 < level s + 2 := by
    apply mono.lt_iff_lt.mp
    rw [show level s+2=level s+1+1 by omega,succ,succ]
    linarith only [hi,hu]
  have hh := Tiny.retained ha h
  have hm := (bounds a (level s / 8)).1
  unfold rank
  exact member.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hfit⟩

theorem offered_above (hp : p ∈ palette r a g) {s : ℚ} (hs : 0 < s)
    (hh : g < rank a s) : mesh.right p.2 ≤ (1/2^154)*s := by
  have hu := (mem_Ico.mp (member.mp hp).1).2
  have hf := first_mono a (show g+1 ≤ group a (level s/8) from hh)
  have hl := (bounds a (level s/8)).1
  have hk : p.2.1+155 ≤ level s := by omega
  have h := (mono.monotone hk).trans (bracket hs).1
  apply (mesh.band p.2).2.trans
  rw [succ]
  apply (mul_le_of_le_one_left (by linarith [positive p.2.1])
    (show 1-3*mesh.γ ≤ 1 by linarith [mesh.pos])).trans
  have eq : 1/2^154 * pow2 (p.2.1+155) = 2*pow2 p.2.1 := by
    rw [pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    norm_num [pow2]
    ring
  rw [← eq]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

def width (p : Cell) := mesh.width p.2.1
def lo (C : ℚ) (p : Cell) :=
  if p.1 then C - mesh.right p.2 else mesh.left p.2

def Apart (C : ℚ) (p q : Cell) :=
  lo C p + width p ≤ lo C q ∨ lo C q + width q ≤ lo C p

variable {C r : ℚ} {p q : Cell} {a : ℕ} {g g' : ℤ}

theorem left_nonneg (c : mesh.Cell) : 0 ≤ mesh.left c :=
  (mul_nonneg (by linarith [mesh.small]) (positive c.1).le).trans (mesh.band c).1

theorem endpoints (p : Cell) :
    (p.1 = false ∧ lo C p = mesh.left p.2 ∧ lo C p + width p = mesh.right p.2) ∨
    (p.1 = true ∧ lo C p = C - mesh.right p.2 ∧ lo C p + width p = C - mesh.left p.2) := by
  rcases p with ⟨a,c⟩
  cases a
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,by simp [lo,width,Grid.right]; ring⟩

theorem stored (hr : 2*r ≤ C) (hp : mesh.right p.2 ≤ r) :
    0 ≤ lo C p ∧ lo C p + width p ≤ C ∧
      (lo C p + width p ≤ r ∨ C-r ≤ lo C p) := by
  have hn := left_nonneg p.2
  have hw : 0 < width p := mesh.width_pos _
  rcases endpoints (C := C) p with ⟨_,h,h'⟩ | ⟨_,h,h'⟩
  · exact ⟨h.symm ▸ hn,by linarith,.inl (h'.trans_le hp)⟩
  · exact ⟨by linarith,by linarith,.inr (by linarith)⟩

theorem apart (hr : 2*r ≤ C) (hp : mesh.right p.2 ≤ r) (hq : mesh.right q.2 ≤ r)
    (ne : p ≠ q) : Apart C p q := by
  have hs (h : p.1 = q.1) := mesh.apart p.2 q.2 (fun e => ne (Prod.ext h e))
  unfold Apart
  rcases endpoints (C := C) p with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases endpoints (C := C) q with ⟨x,y,z⟩|⟨x,y,z⟩
  · rw [c,z,y,b]
    exact hs (a.trans x.symm)
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · rcases hs (a.trans x.symm) with h|h
    · exact .inr (by linarith)
    · exact .inl (by linarith)

theorem across_groups (hr : 2*r ≤ C) (h : g < g') (hp : p ∈ palette r a g)
    (hq : q ∈ palette r a g') : Apart C p q := by
  apply apart hr (member.mp hp).2 (member.mp hq).2
  rintro rfl
  have h' := disjoint h hp hq
  unfold Grid.right at h'
  linarith [mesh.width_pos p.2.1]

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ)

def index : Fin (palette r a g).card ≃ (palette r a g) :=
  let key : Cell → Lex (Bool × Lex mesh.Cell) := fun p => toLex (p.1,toLex p.2)
  letI : LinearOrder Cell := LinearOrder.lift' key (by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext rfl (toLex.injective h'))
  ((palette r a g).orderIsoOfFin rfl).toEquiv

def board : Board X m (palette r a g).card where
  T := T
  grid := []
  permit := fun _ _ => false
  lo c := lo X.capacity (index r a g c).val
  width c := width (index r a g c).val

theorem geometry (hr : 2*r ≤ X.capacity) : (board T r a g).Bounds := by
  let d := index r a g
  have bound (c : Fin (palette r a g).card) := stored hr (member.mp (d c).property).2
  exact ⟨fun _ => mesh.width_pos _,fun c => (bound c).1,fun c => (bound c).2.1,
    fun c b h => apart hr (member.mp (d c).property).2 (member.mp (d b).property).2
      (fun he => h (d.injective (Subtype.ext he)))⟩

end SAP.Quantitative.Saturation.Palette
