/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Pullback

@[expose] public section

/-! In each column label a site by the highest live row at or below it.
A permanently occupied first row handles empty columns. -/
namespace SAP.Contact.Grid
open Finset Lax610153.CellGrid Lax610153.TriangleGrid
open scoped Classical
variable {β : Type}

structure Rows (β : Type) where
  a : ℤ
  b : ℤ
  ha : 0 < a
  hb : 0 < b
  l : β → ℤ
  r : β → ℤ
  y : β → ℤ
  bounds : ∀ i, 1 ≤ l i ∧ l i ≤ r i ∧ r i ≤ a ∧ 1 ≤ y i ∧ y i ≤ b
  bottom : ∃ i, l i = 1 ∧ r i = a ∧ y i = 1
  inj : ∀ i j x, l i ≤ x → x ≤ r i → l j ≤ x → x ≤ r j → y i = y j → i = j

namespace Rows
variable (A : Rows β)

def Live (i : β) (x : ℤ) := A.l i ≤ x ∧ x ≤ A.r i

structure Mark (p : Site) (i : β) : Prop where
  live : A.Live i p.1
  low : A.y i ≤ p.2
  best : ∀ j, A.Live j p.1 → A.y j ≤ p.2 → A.y j ≤ A.y i

theorem spine {i : β} {x : ℤ} (h : A.Live i x) : A.Mark (x,A.y i) i :=
  ⟨h,le_rfl,fun _ _ h => h⟩

theorem tag_exists [Fintype β] : ∃ f : Site → β, ∀ p ∈ board A.a A.b, A.Mark p (f p) := by
  obtain ⟨b,bl,br,by'⟩ := A.bottom
  have pick (p : Site) : ∃ i, p ∈ board A.a A.b → A.Mark p i := by
    by_cases h : p ∈ board A.a A.b
    · obtain ⟨⟨h1,h2⟩,h3,_⟩ := mem.mp h
      let S := univ.filter (fun i => A.Live i p.1 ∧ A.y i ≤ p.2)
      have ne : S.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,
        ⟨bl.symm ▸ h1,br.symm ▸ h2⟩,by'.symm ▸ h3⟩⟩
      obtain ⟨i,hi,mx⟩ := S.exists_max_image A.y ne
      obtain ⟨_,hl,hy⟩ := mem_filter.mp hi
      exact ⟨i,fun _ => ⟨hl,hy,fun j lj yj => mx j (mem_filter.mpr ⟨mem_univ _,lj,yj⟩)⟩⟩
    · exact ⟨b,fun hp => (h hp).elim⟩
  exact Classical.skolem.mp pick

variable {A} {f : Site → β} (ok : ∀ p ∈ board A.a A.b, A.Mark p (f p))
include ok

theorem label {p : Site} (hp : p ∈ board A.a A.b) {i : β} (h : A.Mark p i) : f p = i := by
  have g := ok _ hp
  exact A.inj _ _ _ g.live.1 g.live.2 h.live.1 h.live.2
    (le_antisymm (h.best _ g.live g.low) (g.best _ h.live h.low))

theorem all (i : β) : ∃ p ∈ board A.a A.b, f p = i := by
  obtain ⟨a,b,c,d,e⟩ := A.bounds i
  have hp : (A.l i,A.y i) ∈ board A.a A.b := mem.mpr ⟨⟨a,b.trans c⟩,d,e⟩
  exact ⟨_,hp,label ok hp (A.spine ⟨le_rfl,b⟩)⟩

end Rows
end SAP.Contact.Grid
