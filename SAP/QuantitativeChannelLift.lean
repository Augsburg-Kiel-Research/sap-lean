/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelReference

@[expose] public section

/-!
# Lifting an arbitrary flush comparison to the height graph
-/
namespace SAP.Quantitative.Trim.Scene
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    {A : Scene ι} {X : Instance ι} {all : Finset ι}
    {a : Answer ι} {l t r : ℚ} {w : Route ι} {j k : ι} {d : Zone}

theorem margin_ge (A : Scene ι) (X : Instance ι) (all : Finset ι) :
    X.capacity ≤ A.margin X all ∧ (A.L X all).span ≤ A.margin X all ∧
      (A.R X all).span ≤ A.margin X all := by
  unfold margin
  have ha := (A.L X all).span_pos
  have hb := (A.R X all).span_pos
  exact ⟨by linarith only [ha,hb],by linarith only [X.cap_pos,hb],by linarith only [X.cap_pos,ha]⟩

theorem ref_complete (hx : lower X a j ≤ upper X a j) (hy : lower X a k ≤ upper X a k)
    (h₁ : (course X).back.Journey (node X a t) (node X a l) w.1)
    (h₂ : (course X).Journey (node X a t) (node X a r) w.2)
    (hm : ∀ e ∈ line w, e ∈ edges X all ∧ faithful X a e) :
    (ref X a l t r w j k d).Complete X all w := by
  let A := ref X a l t r w j k d
  have hg (e : Tile ι) (he : e ∈ w.1) : e ∈ A.left.list X all := by
    obtain ⟨he,hf⟩ := hm e (List.mem_append.mpr (Or.inl (List.mem_reverse.mpr he)))
    exact List.mem_filter.mpr ⟨he,decide_eq_true fun he => hf j he _ le_rfl hx⟩
  have hh (e : Tile ι) (he : e ∈ w.2) : e ∈ A.right.list X all := by
    obtain ⟨he,hf⟩ := hm e (List.mem_append.mpr (Or.inr he))
    exact List.mem_filter.mpr ⟨he,decide_eq_true fun he => hf k he _ le_rfl hy⟩
  have hw : (A.L X all).Walk (A.L X all).start none w.1 := h₁.encode hg
  have hv : (A.R X all).Walk (A.R X all).start none w.2 := h₂.encode hh
  exact ⟨A.left.complete _ hw (margin_ge _ _ _).2.1,
    A.right.complete _ hv (margin_ge _ _ _).2.2⟩

theorem lift (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (ht : t ∈ ends X)
    (hx : lower X a j ≤ upper X a j) (hy : lower X a k ≤ upper X a k)
    (hj : X.Active j t) (hk : X.Active k t) (h₁ : l ≤ X.start j) (h₂ : X.stop k ≤ r)
    (d : Zone) :
    ∃ w, let A := ref X a l t r w j k d
      A ∈ guesses X all ∧ A.Correct X ∧ A.Complete X all w ∧
      (A.D X all).short w ∧ (∀ e ∈ line w, faithful X a e) ∧
      (A.D X all).pay w = X.value (born X a.tasks l r) ∧ observes X a l r (line w) := by
  have lt := h₁.trans hj.1
  have tr := hk.2.trans_le h₂
  obtain ⟨us,hu,hu',hp,hn,hw₁⟩ := reference ha hd hl ht lt
  obtain ⟨vs,hv,hv',hq,ho,hw₂⟩ := reference ha hd ht hr tr.le
  let w : Route ι := (us.reverse,vs)
  let A := ref X a l t r w j k d
  have he : line w = us ++ vs := by simp [line,w]
  have hw : ∀ e ∈ line w, e ∈ edges X all ∧ faithful X a e := by
    rw [he]
    intro e hh
    exact (List.mem_append.mp hh).elim (hu' e) (hv' e)
  have hz := hu.append hv
  have hm (e : Tile ι) (he' : e ∈ us ++ vs) : e ∈ edges X all :=
    (hw _ (by rw [he]; exact he')).1
  have hs := nonempty hz (lt.trans_lt tr)
  refine ⟨w,ref_mem ht (start_mem hz hs hm) (end_mem hz hs hm)
    (fun e h => (hu' e (List.mem_reverse.mp h)).1) (fun e h => (hv' e h).1),
    ref_correct hx hy h₁ h₂ hj hk hu.reverse hv,ref_complete hx hy hu.reverse hv hw,?_,
    fun _ h => (hw _ h).2,?_,by rw [he]; exact hw₁.append hw₂⟩
  · exact ⟨(A.left.short (A.L X all) w.1).mpr (by change us.reverse.length ≤ (ends X).card; simpa using hn),
      (A.right.short (A.R X all) w.2).mpr ho⟩
  · rw [Scene.pay,he]
    have hh : toll X us + toll X vs = toll X (us ++ vs) := by simp [toll]
    rw [← hh,hp,hq]
    rcases lt.eq_or_lt with rfl|lt
    · have h₀ : born X a.tasks l l = ∅ := eq_empty_iff_forall_notMem.mpr
        fun _ hi => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hi).2.1
      rw [h₀]; simp [Instance.value]
    · exact (split_born _ _ lt tr.le).symm

end SAP.Quantitative.Trim.Scene
