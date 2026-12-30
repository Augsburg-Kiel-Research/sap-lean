/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTile

@[expose] public section

/-!
# The time-segment table

One entry per possible first segment keeps the best continuation.
A potential on cuts lower bounds the result whenever a local tile
can cover each positive decrease and preserve both frontier states.
-/
namespace SAP.Quantitative.Tile
open Finset
variable {ι : Type} [LinearOrder ι] (X : Instance ι) (ts : List (Tile ι))

def options (t : Tile ι) :=
  t :: (ts.filter fun u => decide (Follows X t u)).map (glue t)

def step (t : Tile ι) := ((options X ts t).argmax (pay X)).getD t

def table : ℕ → List (Tile ι)
  | 0 => []
  | k+1 =>
    let prev := table k
    ts.map (step X prev)

def solve (k : ℕ) := X.best ((table X ts k).map Tile.a)

theorem table_size (k : ℕ) : (table X ts (k+1)).length = ts.length := by
  rw [table,List.length_map]

theorem step_best (t : Tile ι) :
    step X ts t ∈ (options X ts t).argmax (pay X) := by
  unfold step
  cases h : (options X ts t).argmax (pay X) with
  | none => exact (List.cons_ne_nil _ _ (List.argmax_eq_none.mp h)).elim
  | some _ => rfl

variable {X ts} {t u : Tile ι}

theorem step_ge (t : Tile ι) (ts : List (Tile ι)) : pay X t ≤ pay X (step X ts t) :=
  List.le_of_mem_argmax List.mem_cons_self (step_best _ _ _)

theorem step_add (ht : Sound X t) (hu : Sound X u) (hm : u ∈ ts) (h : Follows X t u) :
    pay X t + pay X u ≤ pay X (step X ts t) := by
  rw [← h.pay ht hu]
  exact List.le_of_mem_argmax (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨u,List.mem_filter.mpr ⟨hm,decide_eq_true h⟩,rfl⟩)) (step_best _ _ _)

theorem step_spec (ht : Sound X t) (hs : ∀ u ∈ ts, Sound X u) :
    Sound X (step X ts t) ∧ (step X ts t).l = t.l ∧
    front X (step X ts t).a t.l = front X t.a t.l := by
  rcases List.mem_cons.mp (List.argmax_mem (step_best X ts t)) with h | h
  · rw [h]; exact ⟨ht,rfl,rfl⟩
  obtain ⟨u,hu,he⟩ := List.mem_map.mp h
  obtain ⟨hm,hf⟩ := List.mem_filter.mp hu
  have ha := of_decide_eq_true hf
  rw [← he]
  exact ⟨ha.sound ht (hs u hm),rfl,ha.first ht (hs u hm)⟩

theorem table_sound (hs : ∀ t ∈ ts, Sound X t) (k : ℕ) :
    ∀ x ∈ table X ts k, Sound X x := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    rw [table]
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact (step_spec (hs _ ht) ih).1

theorem solve_valid (hs : ∀ t ∈ ts, Sound X t) (k : ℕ) :
    X.Valid (solve X ts k) := by
  apply X.best_valid
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact (table_sound hs k _ ht).valid

variable (X ts)

structure Potential (cuts : Finset ℚ) (a : Answer ι) (P : ℚ → ℚ) : Prop where
  cover : ∀ l ∈ cuts, 0 < P l → ∃ t ∈ ts, t.l = l ∧ t.r ∈ cuts ∧
    front X t.a l = front X a l ∧ front X t.a t.r = front X a t.r ∧
    P l ≤ pay X t + P t.r

def count (cuts : Finset ℚ) (l : ℚ) := (cuts.filter (l ≤ ·)).card

variable {X ts} {cuts : Finset ℚ} {a : Answer ι} {P : ℚ → ℚ} {l : ℚ}

theorem Potential.lower (h : Potential X ts cuts a P) (hs : ∀ t ∈ ts, Sound X t)
    (hl : l ∈ cuts) (hp : 0 < P l) (k : ℕ) (hk : count cuts l ≤ k) :
    ∃ t ∈ table X ts k, t.l = l ∧ front X t.a l = front X a l ∧ P l ≤ pay X t := by
  induction k generalizing l with
  | zero =>
    have hh : 0 < count cuts l := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,le_refl _⟩⟩
    omega
  | succ k ih =>
    obtain ⟨t,ht,he,hr,hu,hv,hw⟩ := h.cover l hl hp
    subst l
    have hg := hs _ ht
    obtain ⟨_,h₁,h₂⟩ := step_spec hg (table_sound hs k)
    rw [table]
    refine ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,h₁,h₂.trans hu,hw.trans ?_⟩
    rcases le_or_gt (P t.r) 0 with hz | hz
    · exact (add_le_of_nonpos_right hz).trans (step_ge _ _)
    have hc : count cuts t.r < count cuts t.l := by
      apply card_lt_card
      exact ⟨
        (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,hg.lt.le.trans (mem_filter.mp hi).2⟩),
        fun e => hg.lt.not_ge (mem_filter.mp (e (mem_filter.mpr ⟨hl,le_refl _⟩))).2⟩
    obtain ⟨u,hm,hl',hf,he⟩ := ih hr hz (by omega)
    have hj : Follows X t u := ⟨hl'.symm,by rw [hl',hf,hv]⟩
    exact (add_le_add_right he _).trans (step_add hg (table_sound hs k _ hm) hm hj)

theorem Potential.bound (h : Potential X ts cuts a P) (hs : ∀ t ∈ ts, Sound X t)
    (hl : l ∈ cuts) : P l ≤ X.value (solve X ts cuts.card).tasks := by
  rcases le_or_gt (P l) 0 with hz | hz
  · exact hz.trans (X.value_nonneg _)
  obtain ⟨t,ht,_,_,he⟩ := h.lower hs hl hz _ (card_filter_le _ _)
  exact he.trans ((X.value_mono (filter_subset _ _)).trans
    (X.le_best (List.mem_map.mpr ⟨t,ht,rfl⟩)))

end SAP.Quantitative.Tile
