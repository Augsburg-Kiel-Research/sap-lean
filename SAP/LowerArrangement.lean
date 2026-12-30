/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerRuns

@[expose] public section

/-! # Assembling the local placements in one common address space -/

namespace SAP.Lower.Gadget.Runs
open Finset
variable {n m P : ℕ} {G : Gadget n m P} (R : G.Runs)
    (win : Fin n → Fin m × Fin 3)
    {j l : Job n m P} {x y : ℚ} {a b c d : ℕ}

inductive Visit : ℕ → ℕ → Job n m P → ℚ → Prop where
  | cell {i : Fin n} {j : Job n m P} {x : ℚ} (hi : R.free i) (hc : G.OpenCell i (win i) j x) :
      Visit i.val (i.val+1) j x
  | run {k : Fin P} {j : Job n m P} {x : ℚ} (h : G.Run (R.src k) k j x) :
      Visit (R.left k) (R.left k+G.D) j x

theorem limits (hj : R.Visit win a b j x) :
    a < b ∧ b ≤ n ∧ useful j = true ∧ 2*b ≤ start j+1 ∧
    ∀ i ∈ R.bars, label i ≤ a ∨ b ≤ label i := by
  have hd := G.large
  cases hj with
  | @cell i _ _ hi hc =>
      have hn := i.isLt
      refine ⟨by omega,hn,?_,?_,fun _ _ => by omega⟩
      · cases hc <;> rfl
      · cases hc <;> simp only [start] <;> omega
  | @run k _ _ h =>
      have hs := R.src_after k
      have hf := R.fits k
      refine ⟨by omega,hf,?_,?_,fun _ hi => R.bar_outside hi k⟩
      · cases h <;> rfl
      · cases h <;> simp only [start] <;> omega

theorem local_bounds (hj : R.Visit win a b j x) :
    floorAt n b ≤ floorAt n b+x ∧ floorAt n b+x+G.height j ≤ wall n a := by
  obtain ⟨ha,hb,_⟩ := R.limits win hj
  rw [wall_distance ha hb]
  cases hj with
  | @cell i _ _ hi hc =>
      obtain ⟨hu,hv⟩ := G.open_bounds hc
      have hw : gapWidth n (Icc (i.val+1) (i.val+1)) = 2*initial n (label i) := by
        simp [gapWidth,label]
      rw [hw]
      constructor <;> linarith
  | @run k _ _ h =>
      obtain ⟨hu,hv⟩ := G.run_bounds h
      have hw : (2 : ℚ)*G.D ≤ gapWidth n (Icc (R.left k+1) (R.left k+G.D)) := by
        let s := Icc (R.left k+1) (R.left k+G.D)
        obtain ⟨hd,_,_,_,hp,_⟩ := widths G.positive
        have hc : s.card = G.D := by unfold s;rw [Nat.card_Icc];omega
        have hl : (G.D : ℚ) ≤ s.sum (initial n) := by
          have h₀ := sum_le_sum (s := s) (f := fun _ => (1 : ℚ)) (g := initial n)
            (fun _ _ => le_add_of_nonneg_right (by positivity))
          simpa [hc] using h₀
        have he : 0 ≤ (((s.card-1 : ℕ) : ℚ)*divider n) := by positivity
        change _ ≤ 2*s.sum (initial n)+(((s.card-1 : ℕ) : ℚ)*divider n)
        linarith
      constructor <;> linarith

theorem pair_local (hj : R.Visit win a b j x) (hl : R.Visit win c d l y)
    (hne : j ≠ l) (ht : G.overlap j l) :
    b ≤ c ∨ d ≤ a ∨ (b=d ∧ G.separate j l x y) := by
  cases hj with
  | @cell i _ _ hi hc =>
      cases hl with
      | @cell i' _ _ _ h' =>
          by_cases he : i=i'
          · subst i'
            exact Or.inr (Or.inr ⟨rfl,G.open_separate hc h' hne ht⟩)
          have hu : i.val ≠ i'.val := fun e => he (Fin.ext e)
          omega
      | @run k _ _ _ => have := hi k;omega
  | @run k _ _ h =>
      cases hl with
      | @cell i _ _ hi _ => have := hi k;omega
      | @run k' _ _ h' =>
          rcases lt_trichotomy k.val k'.val with he|he|he
          · exact Or.inl (R.order k k' he)
          · have he' : k=k' := Fin.ext he
            subst k'
            exact Or.inr (Or.inr ⟨rfl,G.run_separate h h' hne ht⟩)
          · exact Or.inr (Or.inl (R.order k' k he))

theorem above_wall {a b : ℕ} (h : a ≤ b) (hb : b ≤ n) : wall n b ≤ floorAt n a := by
  have hw := wall_ge h hb
  unfold floorAt
  split
  next ha => exact hw.trans (le_add_of_nonneg_right (widths ((Nat.zero_le a).trans_lt ha)).1.le)
  · simpa

theorem pair_global (hj : R.Visit win a b j x) (hl : R.Visit win c d l y)
    (hne : j ≠ l) (ht : G.overlap j l) :
    G.separate j l (floorAt n b+x) (floorAt n d+y) := by
  obtain ⟨h₁,h₂,_⟩ := R.limits win hj
  obtain ⟨h₃,h₄,_⟩ := R.limits win hl
  obtain ⟨lo,hi⟩ := R.local_bounds win hj
  obtain ⟨lo',hi'⟩ := R.local_bounds win hl
  rcases R.pair_local win hj hl hne ht with hc|ha|⟨he,h⟩
  · exact Or.inr (hi'.trans ((above_wall hc (h₃.le.trans h₄)).trans lo))
  · exact Or.inl (hi.trans ((above_wall ha (h₁.le.trans h₂)).trans lo'))
  · rw [he]; exact separate.shift G h

open Classical
def Issued (j : Job n m P) (y : ℚ) : Prop :=
  ∃ a b x, R.Visit win a b j x ∧ y = floorAt n b+x

noncomputable def jobs : Finset (Job n m P) := univ.filter fun j => ∃ y, R.Issued win j y

theorem issue (h : R.Visit win a b j x) : j ∈ R.jobs win :=
  mem_filter.mpr ⟨mem_univ _,_,a,b,x,h,rfl⟩

noncomputable def addr (j : Job n m P) : ℚ :=
  if h : ∃ y, R.Issued win j y then Classical.choose h else 0

theorem issued {j} (hj : j ∈ R.jobs win) : R.Issued win j (R.addr win j) := by
  have h := (mem_filter.mp hj).2
  rw [addr,dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def core : G.Core R.bars where
  jobs := R.jobs win
  addr := R.addr win
  elig j hj := by
    obtain ⟨_,_,_,h,_⟩ := R.issued win hj
    exact (R.limits win h).2.2.1
  lo j hj := by
    obtain ⟨_,b,_,h,he⟩ := R.issued win hj
    have hu := (R.limits win h).2.1
    rw [he,← wall_n n]
    exact (above_wall hu le_rfl).trans (R.local_bounds win h).1
  hi j hj := by
    obtain ⟨a,b,_,h,he⟩ := R.issued win hj
    obtain ⟨ha,hb,_⟩ := R.limits win h
    rw [he]
    exact (R.local_bounds win h).2.trans (wall_ge (Nat.zero_le _) (ha.le.trans hb))
  guard j hj i hi := by
    obtain ⟨a,b,_,h,he⟩ := R.issued win hj
    have ht := (R.limits win h).2.2.2.1
    rw [he]
    exact (above_wall (show b ≤ label i by unfold label;omega)
      (by unfold label;omega)).trans (R.local_bounds win h).1
  bar j hj i hi := by
    obtain ⟨a,b,_,h,he⟩ := R.issued win hj
    obtain ⟨ha,hb,_,_,hout⟩ := R.limits win h
    rw [he]
    rcases hout i hi with hu|hu
    · exact Or.inl ((R.local_bounds win h).2.trans (wall_ge hu (ha.le.trans hb)))
    · right
      change lowerGuard n i + divider n ≤ _
      rw [← bar_top i]
      exact (floor_ge hu (by unfold label;omega)).trans (R.local_bounds win h).1
  pair j hj l hl hne ht := by
    obtain ⟨_,_,_,h,he⟩ := R.issued win hj
    obtain ⟨_,_,_,h',he'⟩ := R.issued win hl
    rw [he,he']
    exact R.pair_global win h h' hne ht

end SAP.Lower.Gadget.Runs
