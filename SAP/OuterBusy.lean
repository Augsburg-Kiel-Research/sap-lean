/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterMeet

@[expose] public section

/-! A protected fragment avoids every private segment, including the
one of its own task. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

variable (tag : ι ↪ Fin (Fintype.card ι)) {a b : Bool}

include D

theorem Rules.label_post (h : p ∈ s a) :
    (label L tag far (p,a)).post = post L p (D.mem h) tag far a :=
  (body_eq (i := (p,a)) tag far (D.mem h) (D.clock _ (D.mem h))).2

theorem Rules.label_body (h : p ∈ s a) :
    (label L tag far (p,a)).rect = ⟨Time.body P.X p.val.1,vertical L p (D.mem h)⟩ :=
  (body_eq (i := (p,a)) tag far (D.mem h) (D.clock _ (D.mem h))).1

theorem Rules.bar_free (hp : p ∈ s a) (hq : (book P s far b).busy q x) :
    ¬ (label L tag far (p,a)).post.on x (ordinate b q) := by
  rw [D.label_post tag hp]
  cases a
  · rintro ⟨he,h⟩
    obtain rfl := single.mp he
    cases b
    · exact D.old_avoids tag hp hq h
    · exact D.high_bar tag hp hq h
  · cases b
    · change (bands P (s false)).busy q x at hq
      have hh := (Classical.choose_spec hq.2).1.1
      have hm (h : (Time.body P.X p.val.1).Has x) : P.X.Meet q.val.1 p.val.1 :=
        (Time.meet P.X _ _).mp ⟨_,hq.1,h⟩
      by_cases hf : far = true
      · simp only [post,hf,ite_true]
        rintro ⟨he,h⟩
        have h' := private_slot tag (D.clock _ (D.mem hp))
        rw [single.mp he] at h'
        exact (D.two_regions hf hh hp (hm h')).2 h
      · simp only [post,ite_true,ite_eq_right hf]
        rintro ⟨h,h'⟩
        exact clear (D.mem (mem_filter.mp hh).1) (D.mem hp)
          (D.ok (mem_filter.mp hh).1 hp (by simp)) ⟨hq.1,middle _⟩ ⟨h,h'⟩
    · change (system (s true) far).busy q x at hq
      obtain ⟨hf,hh,_⟩ := D.high_busy hq
      simp only [post,hf,ite_true]
      exact fun h => D.high_clear hf hh hp h.2

end SAP.Outer
