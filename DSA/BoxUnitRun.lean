/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRun

@[expose] public section

/-!
# Executable unit boxing

A temporal hole must begin at some member's departure. Therefore a
finite scan of the current list suffices for splitting auxiliary rows.
-/

namespace DSA.Box.Algorithm

variable {ι : Type} (X : Instance ι)

def hole (xs : List ι) (t : ℚ) := hull X t xs && !xs.any (active X t)

def cut (xs : List ι) := (xs.map X.stop).find? (hole X xs)

theorem hole_iff (xs : List ι) (t : ℚ) :
    hole X xs t = true ↔ hull X t xs = true ∧ ¬ ∃ i ∈ xs, X.Active i t := by
  simp [hole,active]

theorem cut_none {xs : List ι} (h : cut X xs = none) (t : ℚ)
    (hh : hull X t xs = true) : ∃ i ∈ xs, X.Active i t := by
  by_contra hn
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := (hull_iff _ _ _).mp hh
  have stop (i : ι) (hi : i ∈ xs) (hs : X.start i ≤ t) : X.stop i ≤ t :=
    le_of_not_gt fun h' => hn ⟨i,hi,hs,h'⟩
  let ys := xs.filter (before X t)
  have he : a ∈ ys := List.mem_filter.mpr ⟨ha,decide_eq_true (stop a ha ha')⟩
  have hm : ∃ i, i ∈ ys.argmax X.stop := by
    cases e : ys.argmax X.stop with
    | none => exact (List.ne_nil_of_mem he (List.argmax_eq_none.mp e)).elim
    | some i => exact ⟨i,by simp⟩
  obtain ⟨i,hi⟩ := hm
  obtain ⟨hi',hlt⟩ := List.mem_filter.mp (List.argmax_mem hi)
  have ht : X.stop i ≤ t := of_decide_eq_true hlt
  apply List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨i,hi',rfl⟩)
  apply (hole_iff _ _ _).mpr
  refine ⟨(hull_iff _ _ _).mpr ⟨⟨i,hi',(X.valid i).le⟩,⟨b,hb,ht.trans_lt hb'⟩⟩,?_⟩
  rintro ⟨j,hj,hjl,hjr⟩
  exact hjr.not_ge (List.le_of_mem_argmax
    (List.mem_filter.mpr ⟨hj,decide_eq_true (stop j hj (hjl.trans ht))⟩) hi)

def pieces : ℕ → List ι → List (List ι)
  | 0, _ | _, [] => []
  | n+1, j :: ys =>
    let xs := j :: ys
    match cut X xs with
    | none => [xs]
    | some m => pieces n (xs.filter (before X m)) ++
        pieces n (xs.filter (fun i => !before X m i))

theorem pieces_spec (n : ℕ) (xs : List ι) (hlen : xs.length ≤ n) :
    Pieces X xs (pieces X n xs) := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by simpa using hlen
    rw [he,pieces]
    constructor <;> simp
  | succ n ih =>
    cases xs with
    | nil => change Pieces X [] []; constructor <;> simp
    | cons i l =>
      let ys := i::l
      rw [pieces]
      dsimp only
      cases he : cut X (i::l) with
      | none =>
        refine ⟨by simp,by simp,?_,?_⟩
        · intro t
          exact (List.length_filter_le _ _).trans (by simp)
        · intro t hp
          obtain ⟨z,hz,hz'⟩ := units_pos.mp hp
          rw [List.mem_singleton.mp hz] at hz'
          exact cut_none X he t hz'
      | some m =>
        obtain ⟨hh,ha⟩ := (hole_iff X ys m).mp (List.find?_some he)
        obtain ⟨⟨a,hi,hit⟩,⟨j,hj,hjt⟩⟩ := (hull_iff _ _ _).mp hh
        let p := before X m
        let left := ys.filter p
        let right := ys.filter (fun i => !p i)
        have hi' : a ∈ left := List.mem_filter.mpr
          ⟨hi,decide_eq_true (le_of_not_gt (fun hm => ha ⟨a,hi,hit,hm⟩))⟩
        have hj' : j ∈ right := List.mem_filter.mpr ⟨hj,by simp [p,before,hjt.not_ge]⟩
        have hp : (left ++ right).Perm ys := List.filter_append_perm p _
        have he' := hp.length_eq
        rw [List.length_append] at he'
        have h₁ := List.length_pos_of_mem hi'
        have h₂ := List.length_pos_of_mem hj'
        change ys.length ≤ n+1 at hlen
        apply (ih left (by omega)).join (ih right (by omega)) hp (m := m)
        · exact fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2
        intro u hu
        simp only [right,p,before,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at hu
        exact (lt_of_not_ge (fun h => ha ⟨u,hu.1,h,lt_of_not_ge hu.2⟩)).le

def bands (b : ℕ) (c : ι → ℕ) : ℕ → List ι → List (List ι)
  | 0, _ => []
  | n+1, xs =>
    let p : ι → Bool := fun i => decide (c i / b = n)
    let top := xs.filter p
    pieces X top.length top ++ bands b c n (xs.filter (fun i => !p i))

variable {X} {b s R : ℕ} {xs : List ι}

theorem bands_spec {c : ι → ℕ} (hb : 0 < b) (n : ℕ)
    (hc : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j → c i ≠ c j)
    (hn : ∀ i ∈ xs, c i / b < n) : Bands X b c xs (bands X b c n xs) := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by
      by_contra h
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs h
      exact Nat.not_lt_zero _ (hn i hi)
    rw [he]
    rw [bands]; constructor <;> simp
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
    have ha := pieces_spec X top.length top le_rfl
    have hd := ih (xs := rest)
      (fun i hi j hj => hc i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1) hrest
    rw [bands]; refine ⟨?_,?_,?_⟩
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
        exact (Nat.add_le_add h₁ h₂).trans (by omega)

def auxiliary (X : Instance ι) (b : ℕ) (xs : List ι) (c : ι → ℕ) :=
  bands X b c ((xs.map c).sum + 1) xs

variable [DecidableEq ι]

theorem auxiliary_spec {c : ι → ℕ} (h : Low X R xs.toFinset c) (hb : 0 < b) :
    Bands X b c xs (auxiliary X b xs c) ∧
      ∀ t, committed X b t (auxiliary X b xs c) ≤ units (active X t) xs + (3*R + b) := by
  let n := (xs.map c).sum + 1
  have hc : ∀ i ∈ xs, c i / b < n := by
    intro i hi
    have hsum : c i ≤ (xs.map c).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hsum)
  have hh := bands_spec (X := X) hb n
    (fun i hi j hj => h.proper i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj)) hc
  refine ⟨hh,?_⟩
  intro t
  let M := units (active X t) xs + 3*R
  have ha : (here X xs.toFinset t).card ≤ units (active X t) xs := by
    have he : here X xs.toFinset t = (xs.filter (active X t)).toFinset := by
      ext i
      simp [here,active]
    rw [he]
    exact List.toFinset_card_le _
  have hn := hh.count t (M / b + 1) (fun i hi hit => by
    have hlow := h.bound i (List.mem_toFinset.mpr hi) t hit
    have hm : c i ≤ M := by unfold M; omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hm))
  exact (Nat.mul_le_mul_left b hn).trans (by
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.mul_div_le M b) _)

def unit (X : Instance ι) (b s : ℕ) (xs : List ι) :=
  let v := assign X b s xs
  auxiliary X b v.1.residual v.2 ++ v.1.ordinary

theorem unit_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (xs : List ι) :
    UnitBoxes X b s xs (unit X b s xs) := by
  let g := (assign X b s xs).1
  let c := (assign X b s xs).2
  obtain ⟨hg,hc⟩ := assign_spec X hb hs xs
  let aux := auxiliary X b g.residual c
  obtain ⟨ha,hload⟩ := auxiliary_spec hc hb
  change UnitBoxes X b s xs (aux ++ g.ordinary)
  refine ⟨?_,?_,?_⟩
  · rw [List.flatten_append]
    exact (ha.perm.append_right _).trans hg.perm
  · intro ys hy
    exact (List.mem_append.mp hy).elim (ha.room ys) (fun h => short_room X (hg.sized ys h))
  · intro t
    have he : committed X b t (aux ++ g.ordinary) =
        committed X b t aux + committed X b t g.ordinary := by
      simp only [committed, units_append, Nat.mul_add]
    rw [he]
    have h₁ := hg.load t
    have h₂ := Nat.mul_le_mul_left s (hload t)
    unfold loss
    simp only [Nat.mul_add] at h₁ h₂ ⊢
    dsimp only [aux,g,c] at h₁ h₂ ⊢
    omega

end DSA.Box.Algorithm
