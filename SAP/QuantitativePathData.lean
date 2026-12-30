/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeArcTable
public import SAP.CellsSchedule
public import SAP.Exact
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Layer choices with an optional task

Each edge announces a width as well as a path reward. A layer may
witness one task at exactly that width. The list also includes the
unattached edge carrying its width as a zero-height mark.
-/
namespace SAP.Quantitative.Path
open Finset Cells
variable {ι E σ : Type} {X : Instance ι} {m : ℕ}

structure Board (T : Schedule X m) (E σ : Type) where
  edges : Finset E
  src : E → σ
  dst : E → σ
  slot : E → ℕ
  limit : E → ℚ
  reward : E → ℚ
  permit : ι → Bool
  time : ∀ e ∈ edges, slot e < m
  cap : ∀ e ∈ edges, limit e ≤ X.capacity

abbrev Choice (E ι : Type) := E ×ₗ Option ι
def step (x : Choice E ι) := (ofLex x).1
def name (x : Choice E ι) := (ofLex x).2

namespace Board
variable {T : Schedule X m} (B : Board T E σ)

def Active (i : ι) (e : E) : Prop := T.first i ≤ B.slot e ∧ B.slot e ≤ T.last i
instance (i : ι) (e : E) : Decidable (B.Active i e) := by unfold Active; infer_instance

def Allowed (i : ι) (e : E) := B.permit i ∧ B.Active i e ∧ X.height i ≤ B.limit e
instance (i : ι) (e : E) : Decidable (B.Allowed i e) := by unfold Allowed; infer_instance

def arc (x : Choice E ι) : Arc σ :=
  let e := step x
  { src := B.src e
    dst := B.dst e
    time := B.slot e
    first := min (B.slot e) ((name x).elim (B.slot e) T.first)
    last := max (B.slot e) ((name x).elim (B.slot e) T.last)
    left := min_le_left _ _
    right := le_max_left _ _
    top := B.limit e - (name x).elim 0 X.height
    depth := B.limit e }

def pay (x : Choice E ι) := B.reward (step x) + (name x).elim 0 X.profit

structure Route (p : Finset E) : Prop where
  sub : p ⊆ B.edges
  inj : Set.InjOn B.slot p
  full : p.image B.slot = range m
  next : ∀ e ∈ p, ∀ f ∈ p, B.slot e + 1 = B.slot f → B.dst e = B.src f

theorem meet_iff (T : Schedule X m) (i j : ι) :
    (T.first i ≤ T.last j ∧ T.first j ≤ T.last i) ↔ X.Meet i j := by
  constructor
  · intro h
    rcases le_total (T.first i) (T.first j) with hi|hj
    · have ha := (T.starts i j).mp ⟨hi,h.2⟩
      exact ⟨ha.1.trans_lt (X.valid _),ha.2⟩
    · have ha := (T.starts j i).mp ⟨hj,h.1⟩
      exact ⟨ha.2,ha.1.trans_lt (X.valid _)⟩
  · intro h
    rcases le_total (X.start i) (X.start j) with hi|hj
    · obtain ⟨hl,hu⟩ := (T.starts i j).mpr ⟨hi,h.2⟩
      exact ⟨hl.trans (T.length _),hu⟩
    · obtain ⟨hl,hu⟩ := (T.starts j i).mpr ⟨hj,h.1⟩
      exact ⟨hu,hl.trans (T.length _)⟩

variable [LinearOrder E] [LinearOrder ι] [Fintype ι]

def names : Finset (Option ι) := insert none (univ.image some)

def pool := ((B.edges ×ˢ names).map toLex.toEmbedding).filter
  (fun x => ∀ i ∈ name x, B.Allowed i (step x))

omit [LinearOrder E] in
theorem pool_size : B.pool.card ≤ B.edges.card * (Fintype.card ι + 1) := by
  apply (card_filter_le _ _).trans
  rw [card_map,card_product]
  apply Nat.mul_le_mul_left
  rw [names,card_insert_of_notMem (by simp)]
  exact Nat.add_le_add_right (card_image_le.trans_eq card_univ) _

variable {B} {x y : Choice E ι} {i j : ι} {u : Finset (Choice E ι)}

omit [LinearOrder E] in
theorem mem_pool : x ∈ B.pool ↔ step x ∈ B.edges ∧ ∀ i ∈ name x, B.Allowed i (step x) := by
  obtain ⟨⟨e,z⟩,rfl⟩ := toLex.surjective x
  have hn : z ∈ (names : Finset (Option ι)) := by cases z <;> simp [names]
  rw [pool,mem_filter]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨_,hg,he⟩ := mem_map.mp h
    obtain rfl := toLex.injective he
    exact ⟨(mem_product.mp hg).1,h'⟩
  · exact fun h => ⟨mem_map.mpr ⟨_,mem_product.mpr ⟨h.1,hn⟩,rfl⟩,h.2⟩

omit [LinearOrder E] in
theorem body (hx : x ∈ B.pool) (he : name x = some i) :
    B.Allowed i (step x) ∧ (B.arc x).first = T.first i ∧
    (B.arc x).last = T.last i ∧ (B.arc x).top = B.limit (step x) - X.height i := by
  have ha := (mem_pool.mp hx).2 i he
  exact ⟨ha,by simp [arc,he,min_eq_right ha.2.1.1],
    by simp [arc,he,max_eq_right ha.2.1.2],by simp [arc,he]⟩

omit [LinearOrder ι] [LinearOrder E] [Fintype ι] in
theorem mark (B : Board T E σ) (he : name x = none) :
    (B.arc x).first = B.slot (step x) ∧ (B.arc x).last = B.slot (step x) ∧
    (B.arc x).top = B.limit (step x) := by simp [arc,he]

omit [LinearOrder ι] [LinearOrder E] [Fintype ι] in
theorem step_inj (h : Legal B.arc u) : Set.InjOn (step : Choice E ι → E) u :=
  fun _ hx _ hy he => h.inj hx hy (congrArg B.slot he)

omit [LinearOrder E] in
theorem name_inj (hs : u ⊆ B.pool) (h : Legal B.arc u)
    (hx : x ∈ u) (hy : y ∈ u) (he : name x = some i) (hf : name y = some i) : x = y := by
  obtain ⟨_,h₁,h₂,_⟩ := body (hs hx) he
  obtain ⟨ha,_,_,_⟩ := body (hs hy) hf
  by_contra hn
  have hh : (B.arc x).Hits (B.arc y).time := by rw [Arc.Hits,h₁,h₂]; exact ha.2.1
  exact ((h x hx y hy hn).elim (fun k => k.clear (by
    obtain ⟨_,h₃,h₄,_⟩ := body (hs hy) hf
    rw [Arc.Hits,h₃,h₄]; exact (body (hs hx) he).1.2.1)) (fun k => k.clear hh))

theorem route (hs : u ⊆ B.pool) (h : Full B.arc m u) : B.Route (u.image step) := by
  constructor
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (mem_pool.mp (hs hx)).1
  · intro e he f hf eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    exact congrArg step (h.1.inj hx hy eq)
  · rw [image_image]; exact h.2
  · intro e he f hf eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    have ne : x ≠ y := by rintro rfl; omega
    exact (h.1 x hx y hy ne).connected eq

end Board
end SAP.Quantitative.Path
