/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSupport

@[expose] public section

/-!
# Executable marked-slot recursion

The outer recursion removes at least one request. The inner loop visits
the nonempty gap keys only. Siblings make their row choices independently.
-/

namespace DSA.Box.Algorithm
open Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {b s R : ℕ}
    {A B C : Finset ι} {c : ι → ℕ} {xs ys zs : List ι}

abbrev Output (ι : Type) := Cohort ι × (ι → ℕ)

def combineRows (A B : Finset ι) (f g : ι → ℕ) :=
  let ab := A ∪ B
  fun i => if i ∈ ab then f i else g i

theorem combineRows_spec {c₁ c₂ : ι → ℕ} (h₁ : Low X R (A ∪ B) c₁) (h₂ : Low X R (A ∪ C) c₂)
    (he₁ : ∀ i ∈ A, c₁ i = c i) (he₂ : ∀ i ∈ A, c₂ i = c i)
    (hd : ∀ i ∈ B, ∀ j ∈ C, ¬ X.Meet i j) :
    Low X R (A ∪ (B ∪ C)) (combineRows A B c₁ c₂) ∧ ∀ i ∈ A, combineRows A B c₁ c₂ i = c i := by
  let color := fun i => if i ∈ A ∪ B then c₁ i else c₂ i
  have heL (i : ι) (hi : i ∈ A ∪ B) : color i = c₁ i := ite_eq_left hi
  have heR (i : ι) (hi : i ∈ A ∪ C) : color i = c₂ i := by
    by_cases h : i ∈ A ∪ B
    · rw [heL i h]
      have hA : i ∈ A := by
        rcases mem_union.mp h with h | h
        · exact h
        rcases mem_union.mp hi with hi | hi
        · exact hi
        exact False.elim (hd i h i hi (X.meet_of_active (X.active_start i) (X.active_start i)))
      rw [he₁ i hA,he₂ i hA]
    · exact ite_eq_right h
  have incL : A ∪ B ⊆ A ∪ (B ∪ C) := union_subset_union (le_refl _) subset_union_left
  have incR : A ∪ C ⊆ A ∪ (B ∪ C) := union_subset_union (le_refl _) subset_union_right
  refine ⟨show Low X R _ color from ⟨?_,?_⟩, fun i hi => (heL i (mem_union_left _ hi)).trans (he₁ i hi)⟩
  · intro i hi j hj hij hm
    by_cases h : i ∈ A ∪ B ∧ j ∈ A ∪ B
    · rw [heL i h.1, heL j h.2]
      exact h₁.proper i h.1 j h.2 hij hm
    have h' : i ∈ A ∪ C ∧ j ∈ A ∪ C := by
      have hbc : i ∈ B → j ∈ C → False := fun h k => hd i h j k hm
      have hcb : j ∈ B → i ∈ C → False := fun h k => hd j h i k (X.meet_symm hm)
      simp only [mem_union] at hi hj h ⊢
      tauto
    rw [heR i h'.1,heR j h'.2]
    exact h₂.proper i h'.1 j h'.2 hij hm
  · intro i hi t ht
    by_cases h : i ∈ A ∪ B
    · rw [heL i h]
      exact (h₁.bound i h t ht).trans_le (Nat.add_le_add_right (card_le_card (here_mono incL t)) _)
    · have h' : i ∈ A ∪ C := by
        simp only [mem_union] at hi h ⊢
        tauto
      rw [heR i h']
      exact (h₂.bound i h' t ht).trans_le (Nat.add_le_add_right (card_le_card (here_mono incR t)) _)

def Works (X : Instance ι) (b s R : ℕ) (A : Finset ι) (c : ι → ℕ)
    (xs : List ι) (o : Output ι) :=
  Correct X b s xs o.1 ∧ Low X R (A ∪ o.1.residual.toFinset) o.2 ∧ ∀ i ∈ A, o.2 i = c i

def empty (c : ι → ℕ) : Output ι := (⟨[],[]⟩,c)

theorem empty_spec (hc : Low X R A c) : Works X b s R A c [] (empty c) := by
  refine ⟨⟨by simp [empty],by simp [empty,Sized],by simp [empty,committed]⟩,?_,by simp [empty]⟩
  simpa [empty] using hc

def sibling (A : Finset ι) (u v : Output ι) : Output ι :=
  (u.1.join v.1,combineRows A u.1.residual.toFinset u.2 v.2)

theorem sibling_spec {u v : Output ι} (hy : Works X b s R A c ys u)
    (hz : Works X b s R A c zs v) (hp : (ys ++ zs).Perm xs)
    (hd : ∀ i ∈ ys, ∀ j ∈ zs, ¬ X.Meet i j) :
    Works X b s R A c xs (sibling A u v) := by
  refine ⟨hy.1.join hz.1 hp,?_⟩
  simp only [sibling,Cohort.join,List.toFinset_append]
  exact combineRows_spec hy.2.1 hz.2.1 hy.2.2 hz.2.2 (fun i hi j hj =>
    hd i (hy.1.residual_mem (List.mem_toFinset.mp hi)) j
      (hz.1.residual_mem (List.mem_toFinset.mp hj)))

def gaps (X : Instance ι) (A : Finset ι) (c : ι → ℕ) (ms : List ℚ)
    (solve : List ι → Output ι) : ℕ → List ι → Output ι
  | 0, _ | _, [] => empty c
  | n+1, j :: ys =>
    let k := key ms (X.start j)
    let p := fun i => decide (key ms (X.start i) = k)
    sibling A (solve ((j :: ys).filter p))
      (gaps X A c ms solve n ((j :: ys).filter (fun i => !p i)))

theorem gaps_spec {ms : List ℚ} {solve : List ι → Output ι} (hc : Low X R A c)
    (hk : ∀ i ∈ xs, ∀ t, X.Active i t → key ms t = key ms (X.start i))
    (hsolve : ∀ (k : List ℚ) (ys : List ι), ys.Sublist xs →
      (∀ i ∈ ys, key ms (X.start i) = k) → Works X b s R A c ys (solve ys)) :
    Works X b s R A c xs (gaps X A c ms solve xs.length xs) := by
  suffices ∀ n (ys : List ι), ys.length ≤ n → ys.Sublist xs →
      Works X b s R A c ys (gaps X A c ms solve n ys) from
    this xs.length xs le_rfl (List.Sublist.refl _)
  intro n
  induction n with
  | zero =>
    intro ys h _
    have he : ys = [] := by simpa using h
    rw [he,gaps]
    exact empty_spec hc
  | succ n ih =>
    intro ys hlen hsub
    cases ys with
    | nil => exact empty_spec hc
    | cons j ys =>
      let k := key ms (X.start j)
      let p : ι → Bool := fun i => decide (key ms (X.start i) = k)
      have hyes := hsolve k ((j::ys).filter p) (List.filter_sublist.trans hsub)
        (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
      have hs := shorter (xs := j::ys) (i := j) (p := p) (by simp) (by simp [p,k])
      have hno := ih ((j::ys).filter fun i => !p i) (by omega) (List.filter_sublist.trans hsub)
      rw [gaps]
      apply sibling_spec hyes hno (List.filter_append_perm p (j::ys))
      intro a ha z hz hm
      obtain ⟨t,hat,hzt⟩ := (X.meet_iff).mp hm
      obtain ⟨ha',ha''⟩ := List.mem_filter.mp ha
      obtain ⟨hz',hz''⟩ := List.mem_filter.mp hz
      have he := (hk z (hsub.subset hz') t hzt).symm.trans (hk a (hsub.subset ha') t hat)
      have he' : p z = p a := by simp [p, he]
      simp [he',ha''] at hz''

def run (X : Instance ι) (b s : ℕ) : ℕ → Finset ι → (ι → ℕ) → List ι → Output ι
  | 0, _, c, _ | _, _, c, [] => empty c
  | n+1, A, c, j :: ys =>
    let xs := j::ys
    let ms := markers X A xs (X.start j)
    let p := hits X ms
    let yes := xs.filter p
    let rest := xs.filter (fun i => !p i)
    let g := balanced X b s (levels (b*s*s)) ms yes
    let B := g.residual.toFinset
    let c' := extend X A c xs g.residual
    let v := gaps X (A ∪ B) c' ms (run X b s n (A ∪ B) c') rest.length rest
    (g.join v.1,v.2)

theorem run_spec (hb : 0 < b) (hs : 0 < s) (hR : R = budget (b*s*s)) (n : ℕ)
    (hlen : xs.length ≤ n) (hc : Low X R A c)
    (hd : ∀ i ∈ xs, i ∉ A) (hv : (changing X A (support X xs)).card ≤ 2*R) :
    Works X b s R A c xs (run X b s n A c xs) := by
  induction n generalizing xs A c with
  | zero =>
    have he : xs = [] := by simpa using hlen
    rw [he,run]
    exact empty_spec hc
  | succ n ih =>
    cases xs with
    | nil => exact empty_spec hc
    | cons j ys =>
      let xs := j :: ys
      let D := support X xs
      let ms := markers X A xs (X.start j)
      have hms : ms = marks X D A (X.start j) := markers_eq _ _ _ _
      let p := hits X ms
      let yes := xs.filter p
      let rest := xs.filter fun i => !p i
      have hm : ms.length < 2 ^ levels (b*s*s) := by
        have ha := marks_length (X.start j) hv
        rw [hR] at ha
        rw [hms]
        exact ha.trans_lt (marks_fit (Nat.mul_pos (Nat.mul_pos hb hs) hs))
      have hh : Hit X ms yes := fun i hi => hits_iff.mp (List.mem_filter.mp hi).2
      let g := balanced X b s (levels (b*s*s)) ms yes
      have hgood : Correct X b s yes g ∧ Peak X R g.residual := by
        rw [hR]
        exact balanced_correct hb hs _ (hms ▸ marks_sorted _ _ _ _) hm hh
      obtain ⟨hg,hpeak⟩ := hgood
      let B := g.residual.toFinset
      have hB (i : ι) (hi : i ∈ B) : i ∈ yes := hg.residual_mem (List.mem_toFinset.mp hi)
      let c' := extend X A c xs g.residual
      have hext := extend_spec hc hd (fun i hi => (List.mem_filter.mp (hg.residual_mem hi)).1)
        hv hpeak
      have hkey (i : ι) (hi : i ∈ rest) (t : ℚ) (ha : X.Active i t) :
          key ms t = key ms (X.start i) := by
        apply avoid_key _ ha
        intro m hmem hac
        have hey : p i = true := hits_iff.mpr ⟨m,hmem,hac⟩
        have hno := (List.mem_filter.mp hi).2
        simp [hey] at hno
      have hpm : X.start j ∈ ms := by rw [hms]; exact marks_progress _ _ _ _
      have hsml : rest.length < (j::ys).length := shorter (i := j)
        (List.mem_cons_self ..) (hits_iff.mpr ⟨X.start j,hpm,X.active_start j⟩)
      let v := gaps X (A ∪ B) c' ms (run X b s n (A ∪ B) c') rest.length rest
      have hr : Works X b s R (A ∪ B) c' rest v := by
        apply gaps_spec hext.1 hkey
        intro k zs hy hk
        have hend : ∀ i ∈ changing X A D, X.start i ∈ ms ∧ X.stop i ∈ ms := by
          rw [hms]
          exact marks_endpoints _
        have hv' : (changing X (A ∪ B) (gap D ms k)).card ≤ 2*R :=
          gap_bound k hend (fun i hi => hh i (hB i hi)) hpeak.here_le
        have hlen' := hy.length_le
        apply ih (by omega) hext.1
        · intro i hi hmem
          obtain ⟨hi',hno⟩ := List.mem_filter.mp (hy.subset hi)
          rcases mem_union.mp hmem with hmem | hmem
          · exact hd i hi' hmem
          · have hey : p i = true := (List.mem_filter.mp (hB i hmem)).2
            simp [hey] at hno
        · apply le_trans _ hv'
          apply card_le_card (restrict_changes _)
          intro i hi t ha
          have hi' := hy.subset hi
          exact ⟨⟨i,(List.mem_filter.mp hi').1,ha⟩,(hkey i hi' t ha).trans (hk i hi)⟩
      change Works X b s R A c xs (g.join v.1,v.2)
      refine ⟨hg.join hr.1 (List.filter_append_perm p xs), ?_,
        fun i hi => (hr.2.2 i (mem_union_left _ hi)).trans (hext.2 i hi)⟩
      simp only [Cohort.join,List.toFinset_append,← Finset.union_assoc]
      exact hr.2.1

def assign (X : Instance ι) (b s : ℕ) (xs : List ι) := run X b s xs.length ∅ (fun _ => 0) xs

theorem assign_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (xs : List ι) :
    Correct X b s xs (assign X b s xs).1 ∧
      Low X (budget (b*s*s)) (assign X b s xs).1.residual.toFinset (assign X b s xs).2 := by
  have h := run_spec (X := X) (A := ∅) (c := fun _ => 0) hb hs rfl xs.length le_rfl
    ⟨by simp,by simp⟩ (by simp) (by simp [changing,touching])
  exact ⟨h.1,by simpa [assign] using h.2.1⟩

end DSA.Box.Algorithm
