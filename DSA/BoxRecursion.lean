/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxGaps

@[expose] public section

/-!
# Recursing on the gaps between marked slots

Every call marks at least one request. The induction parameter for termination
is separate from the depth of the balanced recursion on the marks. There is
no input-size term in the upper bound on the row numbers.
-/

namespace DSA.Box

open Finset

variable {ι : Type} [DecidableEq ι] (X : Instance ι)

/-- Both outputs of one recursive call, with all earlier row choices preserved. -/
def Assigned (b s R : ℕ) (A : Finset ι) (c : ι → ℕ) (xs : List ι) : Prop :=
  ∃ g : Cohort ι, Correct X b s xs g ∧
    ∃ c', Low X R (A ∪ g.residual.toFinset) c' ∧ ∀ i ∈ A, c' i = c i

variable {X} {b s R : ℕ} {A : Finset ι} {c : ι → ℕ} {xs ys zs : List ι}
    {D : ℚ → Prop}

theorem Assigned.nil (hc : Low X R A c) : Assigned X b s R A c [] := by
  refine ⟨⟨[],[]⟩, ⟨by simp, by simp [Sized], by simp [committed]⟩, c, ?_, by simp⟩
  simpa using hc

theorem Assigned.join (hy : Assigned X b s R A c ys) (hz : Assigned X b s R A c zs)
    (hp : (ys ++ zs).Perm xs) (hd : ∀ i ∈ ys, ∀ j ∈ zs, ¬ X.Meet i j) :
    Assigned X b s R A c xs := by
  obtain ⟨u,hu,cu,hcu,heu⟩ := hy
  obtain ⟨v,hv,cv,hcv,hev⟩ := hz
  refine ⟨u.join v,hu.join hv hp,?_⟩
  simp only [Cohort.join, List.toFinset_append]
  exact hcu.merge hcv heu hev (fun i hi j hj =>
    hd i (hu.residual_mem (List.mem_toFinset.mp hi)) j
      (hv.residual_mem (List.mem_toFinset.mp hj)))

omit [DecidableEq ι] in
theorem shorter {p : ι → Bool} {i : ι} (hi : i ∈ xs) (hp : p i = true) :
    (xs.filter fun j => !p j).length < xs.length := by
  have hh := (List.filter_append_perm p xs).length_eq
  rw [List.length_append] at hh
  have he : 0 < (xs.filter p).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,hp⟩)
  omega

/-- Combine calls from disjoint gap keys. -/
theorem assemble {ms : List ℚ} (hc : Low X R A c)
    (hk : ∀ i ∈ xs, ∀ t, X.Active i t → key ms t = key ms (X.start i))
    (hsolve : ∀ (k : List ℚ) (ys : List ι), ys.Sublist xs →
      (∀ i ∈ ys, key ms (X.start i) = k) → Assigned X b s R A c ys) :
    Assigned X b s R A c xs := by
  suffices ∀ n (ys : List ι), ys.length ≤ n → ys.Sublist xs → Assigned X b s R A c ys from
    this xs.length xs le_rfl (List.Sublist.refl _)
  intro n
  induction n with
  | zero =>
    intro ys h _
    have he : ys = [] := by simpa using h
    rw [he]
    exact Assigned.nil hc
  | succ n ih =>
    intro ys hlen hsub
    by_cases h : ys = []
    · rw [h]; exact Assigned.nil hc
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil ys h
    let k := key ms (X.start j)
    let p : ι → Bool := fun i => decide (key ms (X.start i) = k)
    have hyes := hsolve k (ys.filter p) (List.filter_sublist.trans hsub)
      (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    have hs := shorter (p := p) hj (by simp [p,k])
    have hno := ih (ys.filter fun i => !p i) (by omega) (List.filter_sublist.trans hsub)
    apply hyes.join hno (List.filter_append_perm p ys)
    intro a ha z hz hm
    obtain ⟨t,hat,hzt⟩ := (X.meet_iff).mp hm
    obtain ⟨ha',ha''⟩ := List.mem_filter.mp ha
    obtain ⟨hz',hz''⟩ := List.mem_filter.mp hz
    have he := (hk z (hsub.subset hz') t hzt).symm.trans (hk a (hsub.subset ha') t hat)
    have he' : p z = p a := by simp [p, he]
    simp [he',ha''] at hz''

def hits (X : Instance ι) (ms : List ℚ) (i : ι) : Bool :=
  ms.any fun t => active X t i

omit [DecidableEq ι] in
theorem hits_iff {ms : List ℚ} {i : ι} :
    hits X ms i = true ↔ ∃ t ∈ ms, X.Active i t := by simp [hits, List.any_eq_true, active]

theorem assign_aux (hb : 0 < b) (hs : 0 < s) (hR : R = budget (b*s*s)) (n : ℕ)
    (hlen : xs.length ≤ n) (hc : Low X R A c)
    (hd : ∀ i ∈ xs, i ∉ A) (hin : ∀ i ∈ xs, ∀ t, X.Active i t → D t)
    (hv : (changing X A D).card ≤ 2*R) : Assigned X b s R A c xs := by
  induction n generalizing xs A c D with
  | zero =>
    have he : xs = [] := by simpa using hlen
    rw [he]
    exact Assigned.nil hc
  | succ n ih =>
    by_cases h : xs = []
    · rw [h]; exact Assigned.nil hc
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil xs h
    let ms := marks X D A (X.start j)
    let p := hits X ms
    let yes := xs.filter p
    let rest := xs.filter fun i => !p i
    have hm : ms.length < 2 ^ levels (b*s*s) := by
      have ha := marks_length (X.start j) hv
      rw [hR] at ha
      exact ha.trans_lt (marks_fit (Nat.mul_pos (Nat.mul_pos hb hs) hs))
    have hh : Hit X ms yes :=
      fun i hi => hits_iff.mp (List.mem_filter.mp hi).2
    let g := balanced X b s (levels (b*s*s)) ms yes
    have hgood : Correct X b s yes g ∧ Peak X R g.residual := by
      rw [hR]
      exact balanced_correct hb hs _ (marks_sorted _ _ _ _) hm hh
    obtain ⟨hg,hpeak⟩ := hgood
    let B := g.residual.toFinset
    have hB (i : ι) (hi : i ∈ B) : i ∈ yes := hg.residual_mem (List.mem_toFinset.mp hi)
    have old (i : ι) (hi : i ∈ B) : i ∈ xs := (List.mem_filter.mp (hB i hi)).1
    obtain ⟨c',hc',he⟩ := hc.extend (B := B) (fun i hi => hd i (old i hi))
      (fun i hi => hin i (old i hi)) hv hpeak.here_le
    have hkey (i : ι) (hi : i ∈ rest) (t : ℚ) (ha : X.Active i t) :
        key ms t = key ms (X.start i) := by
      apply avoid_key _ ha
      intro m hmem hac
      have hey : p i = true := hits_iff.mpr ⟨m,hmem,hac⟩
      have hno := (List.mem_filter.mp hi).2
      simp [hey] at hno
    have hsml : rest.length < xs.length :=
      shorter hj (hits_iff.mpr ⟨X.start j,marks_progress _ _ _ _,X.active_start j⟩)
    have hr : Assigned X b s R (A ∪ B) c' rest := by
      apply assemble hc' hkey
      intro k ys hy hk
      have hv' : (changing X (A ∪ B) (gap D ms k)).card ≤ 2*R :=
        gap_bound k (marks_endpoints _) (fun i hi => hh i (hB i hi)) hpeak.here_le
      have hlen' := hy.length_le
      apply ih (by omega) hc' _ _ hv'
      · intro i hi hmem
        obtain ⟨hi',hno⟩ := List.mem_filter.mp (hy.subset hi)
        rcases mem_union.mp hmem with hmem | hmem
        · exact hd i hi' hmem
        · have hey : p i = true := (List.mem_filter.mp (hB i hmem)).2
          simp [hey] at hno
      · intro i hi t ha
        have hi' := hy.subset hi
        exact ⟨hin i (List.mem_filter.mp hi').1 t ha,(hkey i hi' t ha).trans (hk i hi)⟩
    obtain ⟨v,hv',c'',hc'',he'⟩ := hr
    refine ⟨g.join v, hg.join hv' (List.filter_append_perm p xs), c'', ?_,
      fun i hi => (he' i (mem_union_left _ hi)).trans (he i hi)⟩
    rw [Cohort.join, List.toFinset_append, ← Finset.union_assoc]
    exact hc''

/-- Arbitrary lifetimes. Ordinary boxes and residual jobs partition the input.
The peak-independent bound on the occupied rows holds at every slot. -/
theorem assign (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (xs : List ι) :
    ∃ (g : Cohort ι) (c : ι → ℕ), Correct X b s xs g ∧
      Low X (budget (b*s*s)) g.residual.toFinset c := by
  have h := assign_aux (X := X) (A := ∅) (D := fun _ => True) (c := fun _ => 0)
    hb hs rfl xs.length le_rfl ⟨by simp,by simp⟩ (by simp) (by simp)
    (by simp [changing, touching])
  obtain ⟨g,hg,c,hc,_⟩ := h
  exact ⟨g,c,hg,by simpa using hc⟩

end DSA.Box
