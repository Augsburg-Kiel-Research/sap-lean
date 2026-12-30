/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedBand

@[expose] public section

/-!
# Grouping the explicit sweep by its actual slack values

Only groups of possible one-task and two-task slacks and the outer
band need to be listed. The list therefore stays short even for
input numbers with widely separated binary exponents. A zero slack
is charged at the lowest listed level.
-/
namespace SAP.Mixed
open Finset Tiny Cells
open Cells.Levels
open Quantitative.Cutoff (e)

structure Profile (ι E : Type) where
  slots : Finset ℚ
  scalar : E → ℚ
  floor : E → Bool → ℚ
  space : E → Bool → ℚ
  allow : ι → Bool

namespace Profile
variable {ι σ E : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (F : Profile ι E) (r : ℚ) (hr : 2*r ≤ X.capacity) (a : ℕ)

def indices := insert (0:ℤ) (F.slots.image fun x => group a (level x))
def bottom := (F.indices a).min' (insert_nonempty _ _)
def rank (x : ℚ) := if 0 < x then group a (level x) else F.bottom a

theorem bottom_le {g : ℤ} (hg : g ∈ F.indices a) : F.bottom a ≤ g := min'_le _ _ hg

theorem rank_mem {x : ℚ} (hx : x ∈ F.slots) : F.rank a x ∈ F.indices a := by
  rw [rank]
  split
  · exact mem_insert_of_mem (mem_image_of_mem _ hx)
  · exact min'_mem _ _

theorem high_of_rank {g : ℤ} (hg : g ∈ F.indices a) {x : ℚ} (h : g < F.rank a x) :
    High a g x := by
  rw [rank] at h
  split at h
  next hx => exact ⟨hx,h⟩
  next => exact False.elim (h.not_ge (F.bottom_le a hg))

def place (g : ℤ) (c : Fin (palette r a g).card) := (Layer.index r a g c).val

theorem place_mem (g : ℤ) (c : Fin (palette r a g).card) :
    place r a g c ∈ palette r a g := (Layer.index r a g c).property

def rule (g : ℤ) : Level T E where
  number := g
  k := (palette r a g).card
  lo c := Tiny.lo X.capacity (place r a g c)
  width c := Tiny.width (place r a g c)
  good := Layer.geometry T r a g hr
  keep x := decide (F.rank a (F.scalar x) = g)
  allow i _ := F.allow i
  offer x c := decide (trial.right (place r a g c).2 ≤ F.space x (place r a g c).1)
  test x j := decide (F.floor x (direction j) < threshold a g)

def program := ((F.indices a).sort (· ≤ ·)).map (rule T F r hr a)

theorem size : (F.program T r hr a).length ≤ F.slots.card+1 := by
  rw [program,List.length_map,length_sort]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem mem {g : ℤ} (hg : g ∈ F.indices a) : rule T F r hr a g ∈ F.program T r hr a :=
  List.mem_map.mpr ⟨g,(by simpa using hg),rfl⟩

variable (P : Sweep ι σ E m)

def Bounded := ∀ x edge, F.space x edge ≤ F.floor x edge

def Same (a : ℕ) (g : ℤ) (x y : E) := ∀ edge,
  (F.floor x edge = F.floor y edge ∧ F.space x edge = F.space y edge) ∨
    ((High a g (F.floor x edge) ∧ e*F.floor x edge/2 ≤ F.space x edge) ∧
     (High a g (F.floor y edge) ∧ e*F.floor y edge/2 ≤ F.space y edge))

def Fixed := ∀ (g : ℤ) (s : σ) (xs ys : List E),
    P.walk s xs → P.walk s ys → P.finish s xs = P.finish s ys →
    xs.map P.time = ys.map P.time →
    (∀ x ∈ xs, High a g (F.scalar x)) → (∀ y ∈ ys, High a g (F.scalar y)) →
    ∀ x ∈ xs, ∀ y ∈ ys, P.time x = P.time y → F.Same a g x y

theorem exclusive (hb : F.Bounded) {g h : ℤ} (hgh : g < h) :
    Compatible P (rule T F r hr a g) [rule T F r hr a h] := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  constructor
  · intro c d
    exact across_groups hr hgh (place_mem r a g c) (place_mem r a h d)
  intro es i c d hc hd
  let p := place r a h d
  obtain ⟨x,hx,ht,hi⟩ := hc.2.1 (bit p.1)
  have he : F.floor x (direction (bit p.1)) < threshold a g := of_decide_eq_true ht
  rw [bit_direction] at he
  have hh : trial.right p.2 ≤ F.space x p.1 := of_decide_eq_true (hd.2.2 _ hx hi)
  exact (higher_cell hgh (place_mem r a h d)).not_ge ((hh.trans (hb _ _)).trans he.le)

theorem view {x y : E} {g : ℤ} (ht : P.time x = P.time y) (hs : F.Same a g x y) :
    (rule T F r hr a g).view P x = (rule T F r hr a g).view P y := by
  refine Prod.ext ht (Prod.ext (funext fun c => ?_) (funext fun j => ?_))
  · let p := place r a g c
    change decide (trial.right p.2 ≤ F.space x p.1) = decide (trial.right p.2 ≤ F.space y p.1)
    rcases hs p.1 with h|⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    · rw [h.2]
    · rw [decide_eq_true (hx.available (place_mem _ _ _ c) hx'),
        decide_eq_true (hy.available (place_mem _ _ _ c) hy')]
  · change decide (F.floor x (direction j) < threshold a g) =
      decide (F.floor y (direction j) < threshold a g)
    rcases hs (direction j) with h|⟨⟨hx,_⟩,⟨hy,_⟩⟩
    · rw [h.1]
    · simp [hx.threshold_le.not_gt,hy.threshold_le.not_gt]

end Profile
end SAP.Mixed
