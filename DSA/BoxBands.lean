/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRecursion

@[expose] public section

/-!
# Turning auxiliary rows into requests of height b

Group rows by the quotient of their number by b and use the remainder as
the internal address. Split each group at every temporal hole. At most one
piece per group is present at a slot, and only if a member is present.
-/

namespace DSA.Box

variable {ι : Type} (X : Instance ι)

/-- One family after splitting at temporal holes. -/
structure Pieces (xs : List ι) (boxes : List (List ι)) : Prop where
  perm : boxes.flatten.Perm xs
  nonempty : ∀ ys ∈ boxes, ys ≠ []
  one : ∀ t, units (hull X t) boxes ≤ 1
  live : ∀ t, 0 < units (hull X t) boxes → ∃ i ∈ xs, X.Active i t

variable {X} {xs ys zs : List ι} {boxes : List (List ι)} {b s R : ℕ}

theorem Pieces.zero (h : Pieces X xs boxes) (t : ℚ)
    (ha : ∀ i ∈ xs, ¬ X.Active i t) : units (hull X t) boxes = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨i,hi,hit⟩ := h.live t hp
  exact ha i hi hit

theorem Pieces.join {a d : List (List ι)} (hy : Pieces X ys a) (hz : Pieces X zs d)
    (hp : (ys ++ zs).Perm xs) {m : ℚ}
    (hl : ∀ i ∈ ys, X.stop i ≤ m) (hr : ∀ i ∈ zs, m ≤ X.start i) :
    Pieces X xs (a ++ d) := by
  constructor
  · rw [List.flatten_append]
    exact (hy.perm.append hz.perm).trans hp
  · intro l h
    exact (List.mem_append.mp h).elim (hy.nonempty l) (hz.nonempty l)
  · intro t
    rw [units_append]
    rcases lt_or_ge t m with ht | ht
    · rw [hz.zero t (fun i hi ha => ht.not_ge ((hr i hi).trans ha.1)), Nat.add_zero]
      exact hy.one t
    · rw [hy.zero t (fun i hi ha => ha.2.not_ge ((hl i hi).trans ht)), Nat.zero_add]
      exact hz.one t
  · intro t ha
    rw [units_append] at ha
    rcases (show 0 < units (hull X t) a ∨ 0 < units (hull X t) d by omega) with h | h
    · obtain ⟨i,hi,hit⟩ := hy.live t h
      exact ⟨i,hp.mem_iff.mp (List.mem_append_left _ hi),hit⟩
    · obtain ⟨i,hi,hit⟩ := hz.live t h
      exact ⟨i,hp.mem_iff.mp (List.mem_append_right _ hi),hit⟩

theorem split_holes (X : Instance ι) (xs : List ι) : ∃ boxes, Pieces X xs boxes := by
  suffices ∀ n (ys : List ι), ys.length ≤ n → ∃ boxes, Pieces X ys boxes from
    this xs.length xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys h
    have he : ys = [] := by simpa using h
    rw [he]
    exact ⟨[],by constructor <;> simp⟩
  | succ n ih =>
    intro ys hlen
    by_cases h : ys = []
    · rw [h]; exact ⟨[],by constructor <;> simp⟩
    by_cases hfull : ∀ t, hull X t ys = true → ∃ i ∈ ys, X.Active i t
    · refine ⟨[ys],⟨by simp, by simp [h],?_,?_⟩⟩
      · intro t
        exact (List.length_filter_le _ _).trans (by simp)
      · intro t hp
        obtain ⟨z,hz,hz'⟩ := units_pos.mp hp
        rw [List.mem_singleton.mp hz] at hz'
        exact hfull t hz'
    · obtain ⟨m,hm⟩ := not_forall.mp hfull
      obtain ⟨hh,ha⟩ := not_imp.mp hm
      obtain ⟨⟨i,hi,hit⟩,⟨j,hj,hjt⟩⟩ := (hull_iff _ _ _).mp hh
      let p := before X m
      let left := ys.filter p
      let right := ys.filter (fun i => !p i)
      have hi' : i ∈ left := List.mem_filter.mpr
        ⟨hi,decide_eq_true (le_of_not_gt (fun hm => ha ⟨i,hi,hit,hm⟩))⟩
      have hj' : j ∈ right := List.mem_filter.mpr ⟨hj,by simp [p,before,hjt.not_ge]⟩
      have hp : (left ++ right).Perm ys := List.filter_append_perm p _
      have he := hp.length_eq
      rw [List.length_append] at he
      have h₁ := List.length_pos_of_mem hi'
      have h₂ := List.length_pos_of_mem hj'
      obtain ⟨a,hs⟩ := ih left (by omega)
      obtain ⟨d,hd⟩ := ih right (by omega)
      refine ⟨_,hs.join hd hp (m := m) (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2) ?_⟩
      intro u hu
      simp only [right,p,before,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at hu
      exact (lt_of_not_ge (fun h => ha ⟨u,hu.1,h,lt_of_not_ge hu.2⟩)).le

/-- A nonempty group with one fixed internal row for each of its labels. -/
def Room (X : Instance ι) (b : ℕ) (xs : List ι) : Prop :=
  xs ≠ [] ∧ ∃ f : ι → ℕ, (∀ i ∈ xs, f i < b) ∧
    ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j → f i ≠ f j

structure Bands (X : Instance ι) (b : ℕ) (c : ι → ℕ)
    (xs : List ι) (boxes : List (List ι)) : Prop where
  perm : boxes.flatten.Perm xs
  room : ∀ ys ∈ boxes, Room X b ys
  count : ∀ t k, (∀ i ∈ xs, X.Active i t → c i / b < k) → units (hull X t) boxes ≤ k

theorem make_bands {c : ι → ℕ} (hb : 0 < b) (n : ℕ)
    (hc : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j → c i ≠ c j)
    (hn : ∀ i ∈ xs, c i / b < n) : ∃ boxes, Bands X b c xs boxes := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by
      by_contra h
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs h
      exact Nat.not_lt_zero _ (hn i hi)
    rw [he]
    exact ⟨[],by constructor <;> simp⟩
  | succ n ih =>
    let p : ι → Bool := fun i => decide (c i / b = n)
    let top := xs.filter p
    let rest := xs.filter (fun i => !p i)
    have htop : ∀ i ∈ top, c i / b = n :=
      fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have hrest : ∀ i ∈ rest, c i / b < n := by
      intro i hi
      simp [rest,p] at hi
      have := hn i hi.1
      omega
    obtain ⟨a,ha⟩ := split_holes X top
    obtain ⟨d,hd⟩ := ih (xs := rest)
      (fun i hi j hj => hc i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1) hrest
    refine ⟨a ++ d,⟨?_,?_,?_⟩⟩
    · rw [List.flatten_append]
      exact (ha.perm.append hd.perm).trans (List.filter_append_perm p xs)
    · intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · have ht (i : ι) (hi : i ∈ l) : i ∈ top :=
          ha.perm.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hi⟩)
        refine ⟨ha.nonempty l hl, fun i => c i % b, fun i _ => Nat.mod_lt _ hb, ?_⟩
        intro i hi j hj hij hm he
        change c i % b = c j % b at he
        apply hc i (List.mem_filter.mp (ht i hi)).1 j (List.mem_filter.mp (ht j hj)).1 hij hm
        calc
          c i = c i % b + b * (c i / b) := (Nat.mod_add_div _ _).symm
          _ = c j % b + b * (c j / b) := by rw [he, htop i (ht i hi),htop j (ht j hj)]
          _ = c j := Nat.mod_add_div _ _
      · exact hd.room l hl
    · intro t k h
      rw [units_append]
      by_cases hkn : k ≤ n
      · rw [ha.zero t (fun i hi hi' => (h i (List.mem_filter.mp hi).1 hi').not_ge
          (by rw [htop i hi]; exact hkn)), Nat.zero_add]
        exact hd.count t k (fun i hi => h i (List.mem_filter.mp hi).1)
      · have h₁ := ha.one t
        have h₂ := hd.count t n (fun i hi _ => hrest i hi)
        omega

end DSA.Box
