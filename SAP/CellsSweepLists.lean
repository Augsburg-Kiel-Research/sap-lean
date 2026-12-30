/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepPassing

@[expose] public section

/-! Bounded lists of sets are constructed by iterated insertions. Coordinates and registers use finite lists of rationals and slot numbers. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

variable {m t : ℕ}

def bags {α : Type} [DecidableEq α] (xs : List α) : ℕ → List (Finset α)
  | 0 => [∅]
  | k+1 => ∅ :: (xs ×ˢ bags xs k).map fun z => insert z.1 z.2

theorem bags_in {α : Type} [DecidableEq α] {xs : List α} {U : Finset α} {k : ℕ}
    (hu : U.card ≤ k) (hs : ∀ i ∈ U, i ∈ xs) : U ∈ bags xs k := by
  induction k generalizing U with
  | zero =>
    have e : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hu)
    simp [bags,e]
  | succ k ih =>
    rw [bags]
    rcases eq_empty_or_nonempty U with he|⟨i,hi⟩
    · exact List.mem_cons.mpr (.inl he)
    have hh := card_erase_add_one hi
    have hu' := ih (U := U.erase i) (by omega) fun j hj => hs j (mem_of_mem_erase hj)
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr
      ⟨(i,U.erase i),List.mem_product.mpr ⟨hs i hi,hu'⟩,insert_erase hi⟩))

def rationals (F : Finset ℚ) := F.sort (· ≤ ·)

theorem rational_in {F : Finset ℚ} {u : ℚ} (h : u ∈ F) : u ∈ rationals F :=
  (mem_sort _).mpr h

def tripleList {α : Type} (F : Finset α) (a b c : α → ℚ) (u : ℚ → ℚ → ℚ → α) :=
  (rationals (F.image a) ×ˢ rationals (F.image b) ×ˢ rationals (F.image c)).map
    fun t => u t.1 t.2.1 t.2.2

theorem triple_in {α : Type} {F : Finset α} {z : α} (hz : z ∈ F)
    {a b c : α → ℚ} {u : ℚ → ℚ → ℚ → α} (he : u (a z) (b z) (c z) = z) :
    z ∈ tripleList F a b c u :=
  List.mem_map.mpr ⟨(a z,b z,c z),List.mem_product.mpr ⟨rational_in (mem_image_of_mem _ hz),
    List.mem_product.mpr ⟨rational_in (mem_image_of_mem _ hz),
      rational_in (mem_image_of_mem _ hz)⟩⟩,he⟩

def tags (m : ℕ) := none :: (List.range m).map some
def replies (m : ℕ) := (tags m ×ˢ tags m).map fun q => Reply.mk q.1 q.2

theorem reply_mem {q : Reply} (hl : ∀ i ∈ q.left, i < m)
    (hu : ∀ i ∈ q.right, i < m) : q ∈ replies m := by
  have hh (o : Option ℕ) (h : ∀ i ∈ o, i < m) : o ∈ tags m := by
    cases o with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨i,List.mem_range.mpr (h _ rfl),rfl⟩)
  exact List.mem_map.mpr ⟨(q.left,q.right),List.mem_product.mpr
    ⟨hh _ hl,hh _ hu⟩,rfl⟩

theorem scan_mem (p : ℕ → Prop) [DecidablePred p] (ht : t ≤ m) :
    Signal.scan p m t ∈ replies m := by
  have h := Signal.correct p m t
  exact reply_mem (fun i hi => (h.past.1 i hi).1.trans_le ht)
    (fun i hi => (h.future.1 i hi).2.1)

theorem near_mem (p : ℕ → Prop) [DecidablePred p] (ht : t < m) :
    Signal.near p m t ∈ replies m :=
  reply_mem (fun i hi => ((Signal.correct p m (t+1)).past.1 i hi).1.trans_le ht)
    (fun i hi => ((Signal.correct p m t).future.1 i hi).2.1)

end Scene
end SAP.Quantitative.Saturation
