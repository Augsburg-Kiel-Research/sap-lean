/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativePathSolve

@[expose] public section

/-!
# Sweep edges for an unknown pair of rows

An edge gives the current slot, the ceiling width and the at most
two live explicit placements. Its two endpoint states remember
exactly those placements continuing over the adjacent boundaries.
Active heights and the ceiling reservation are checked locally.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells
variable {ι : Type} [LinearOrder ι] {X : Instance ι} {m : ℕ} (T : Schedule X m)

abbrev Item (ι : Type) := ι ×ₗ ℚ
abbrev Edge (ι : Type) := ℕ ×ₗ ℚ ×ₗ List (Item ι)

def idOf (x : Item ι) := (ofLex x).1
def addr (x : Item ι) := (ofLex x).2
def time (e : Edge ι) := (ofLex e).1
def level (e : Edge ι) := (ofLex (ofLex e).2).1
def live (e : Edge ι) := (ofLex (ofLex e).2).2.toFinset

def src (e : Edge ι) := (live e).filter (fun x => T.first (idOf x) < time e)
def dst (e : Edge ι) := (live e).filter (fun x => time e < T.last (idOf x))
def new (e : Edge ι) := (live e).filter (fun x => T.first (idOf x) = time e)
def reward (e : Edge ι) := ∑ x ∈ new T e, X.profit (idOf x)

def test (ok : ι → Bool) (e : Edge ι) : Prop :=
  time e < m ∧ level e ≤ X.capacity ∧ 0 ≤ level e ∧
  (∀ x ∈ live e, ok (idOf x) = false ∧
    T.first (idOf x) ≤ time e ∧ time e ≤ T.last (idOf x) ∧
    0 ≤ addr x ∧ addr x + X.height (idOf x) ≤ X.capacity - level e) ∧
  (∀ x ∈ live e, ∀ y ∈ live e, x ≠ y →
    idOf x ≠ idOf y ∧
    (addr x + X.height (idOf x) ≤ addr y ∨ addr y + X.height (idOf y) ≤ addr x))

instance (ok : ι → Bool) (e : Edge ι) : Decidable (test T ok e) := by
  unfold test; infer_instance

def records (items : Finset (Item ι)) : Finset (List (Item ι)) :=
  insert [] ((items.image (fun i => [i])) ∪
    ((items ×ˢ items).image (fun t => [t.1,t.2])))

theorem mem_records {items : Finset (Item ι)} (s : Finset (Item ι))
    (hs : s ⊆ items) (hc : s.card ≤ 2) : s.sort (· ≤ ·) ∈ records items := by
  have hh (l : List (Item ι)) (hl : ∀ i ∈ l, i ∈ items) (hn : l.length ≤ 2) :
      l ∈ records items := by
    match l with
    | [] => exact mem_insert_self _ _
    | [a] => exact mem_insert_of_mem (mem_union_left _
        (mem_image.mpr ⟨a,hl a List.mem_cons_self,rfl⟩))
    | [a,b] => exact mem_insert_of_mem (mem_union_right _
        (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hl a List.mem_cons_self,hl b (by simp)⟩,rfl⟩))
    | _::_::_::_ => simp at hn
  exact hh _ (fun _ hi => hs ((mem_sort _).mp hi)) (by simpa)

variable (ok : ι → Bool) (items : Finset (Item ι)) (levels : Finset ℚ)

def edges :=
  (((range m ×ˢ (levels ×ˢ records items)).image
    (fun p => toLex (p.1,toLex p.2)))).filter (test T ok)

def board : Board T (Edge ι) (Finset (Item ι)) where
  edges := edges T ok items levels
  src := src T
  dst := dst T
  slot := time
  limit := level
  reward := reward T
  permit := ok
  time _ h := (mem_filter.mp h).2.1
  cap _ h := (mem_filter.mp h).2.2.1

theorem edges_bound :
    (board T ok items levels).edges.card ≤
      m * (levels.card * (1+items.card + items.card^2)) := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_product,card_range,card_product]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le card_image_le)) _).trans
  rw [card_product,pow_two]
  omega

variable {T ok items levels} {p : Finset (Edge ι)} {e f : Edge ι} {x : Item ι}

theorem checked (hp : (board T ok items levels).Route p) (he : e ∈ p) : test T ok e :=
  (mem_filter.mp (hp.sub he)).2

theorem layer (hp : (board T ok items levels).Route p) {t : ℕ} (ht : t < m) :
    ∃ e ∈ p, time e = t := by
  have he := mem_range.mpr ht
  rw [← hp.full] at he
  exact mem_image.mp he

theorem joint (hp : (board T ok items levels).Route p) (he : e ∈ p) (hf : f ∈ p)
    (ht : time e + 1 = time f) :
    (x ∈ live e ∧ time e < T.last (idOf x)) ↔ (x ∈ live f ∧ T.first (idOf x) < time f) := by
  have hh : dst T e = src T f := hp.next e he f hf ht
  have hx : x ∈ dst T e ↔ x ∈ src T f := by rw [hh]
  simpa only [dst,src,mem_filter] using hx

end SAP.Quantitative.Path.Sweep
