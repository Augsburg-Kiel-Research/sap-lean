/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelHigh

@[expose] public section

/-!
# Optimizing unknown rows against fixed addresses

This includes the empty request and the option of keeping one task
at its lower limit, used for a body crossing a zone boundary.
-/
namespace SAP.Quantitative.Trim.Time
open Finset Tile Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    (X : Instance ι) (all : Finset ι) (u : Answer ι)

def supports (t : Tile ι) :=
  ∀ i ∈ u.tasks, meets X i t →
    openAt X (u.addr i) t ∧ openAt X (u.addr i + X.height i) t

instance (t : Tile ι) : Decidable (supports X u t) := by unfold supports; infer_instance

def permitted := (edges X all).filter fun t => decide (supports X u t)

def fixed (d : State ι) :=
  (course X).tape (permitted X all u) (fun _ => 0) (Tile.pay X) (ends X).card d none

def attach (u : Answer ι) (t : Tile ι) : Tile ι := ⟨t.l,t.r,Rows.join t.a u⟩

def trials :=
  (states X all).flatMap fun d =>
    ((fixed X all u d).table 0 none (ends X).card).map (fun es => attach u (build es))

variable {X all u} {a : Answer ι} {l r : ℚ} {t : Tile ι}

omit [Fintype ι] in
theorem attach_spec (ht : Sound X t) (hd : Disjoint t.a.tasks u.tasks)
    (hi : ∀ i ∈ u.tasks, t.l ≤ X.start i ∧ X.stop i ≤ t.r)
    (hw : Windows.InWindows X (lower X t.a) (upper X t.a) u.tasks (fun i => u.addr i)) :
    Sound X (attach u t) ∧ (course X).src (attach u t) = (course X).src t ∧
      (course X).dst (attach u t) = (course X).dst t ∧
      Tile.pay X (attach u t) = Tile.pay X t + X.value u.tasks := by
  have he (z : ℚ) (hz : z = t.l ∨ z = t.r) : front X (attach u t).a z = front X t.a z := by
    ext ⟨i,p⟩
    rw [mem_front,mem_front]
    constructor
    · rintro ⟨hm,h₁,h₂,hp⟩
      rcases mem_union.mp hm with hm|hm
      · exact ⟨hm,h₁,h₂,(ite_eq_left hm).symm.trans hp⟩
      · obtain ⟨h₃,h₄⟩ := hi _ hm
        rcases hz with rfl|rfl <;> linarith
    · rintro ⟨hm,h₁,h₂,hp⟩
      exact ⟨mem_union_left _ hm,h₁,h₂,(ite_eq_left hm).trans hp⟩
  refine ⟨⟨ht.lt,(Rows.merge ht.valid hw hd).1,?_⟩,
    Prod.ext (by rfl) (he _ (Or.inl rfl)),Prod.ext (by rfl) (he _ (Or.inr rfl)),?_⟩
  · intro i hm
    rcases mem_union.mp hm with hm|hm
    · exact ht.meet _ hm
    · exact ⟨(X.valid i).trans_le (hi _ hm).2,(hi _ hm).1.trans_lt (X.valid i)⟩
  · have hs : Tile.tail X (attach u t).a.tasks t.l = Tile.tail X t.a.tasks t.l ∪ u.tasks := by
      ext i
      simp only [attach,Rows.join,Tile.tail,mem_filter,mem_union]
      constructor
      · rintro ⟨hm|hm,hj⟩
        · exact Or.inl ⟨hm,hj⟩
        · exact Or.inr hm
      · rintro (⟨hm,hj⟩|hm)
        · exact ⟨Or.inl hm,hj⟩
        · exact ⟨Or.inr hm,(hi i hm).1⟩
    change X.value (Tile.tail X (attach u t).a.tasks t.l) = _
    rw [hs]
    exact sum_union (hd.mono_left (filter_subset _ _))

theorem trial_bound (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (h : l < r)
    (hs : u.tasks ⊆ inner X all l r)
    (hw : Windows.InWindows X (lower X a) (upper X a) u.tasks (fun i => u.addr i)) :
    ∃ b ∈ trials X all u, Sound X b ∧ (course X).src b = node X a l ∧
      (course X).dst b = node X a r ∧
      X.value (born X a.tasks l r) + X.value u.tasks ≤ Tile.pay X b := by
  obtain ⟨es,he,hm,hp,hn,_⟩ := reference ha hd hl hr h.le
  let T := fixed X all u (node X a r)
  have he' : node X a r ∈ states X all := end_mem he (nonempty he h) (fun _ hi => (hm _ hi).1)
  have hleg := (Tile.legal_iff X _).mpr hw.fits
  have hg (t : Tile ι) (ht : t ∈ es) : t ∈ permitted X all u := by
    obtain ⟨ht,hf⟩ := hm _ ht
    refine List.mem_filter.mpr ⟨ht,decide_eq_true ?_⟩
    intro i hi h'
    have h₁ := Rat.cast_le.mp (hw.range _ hi).1
    have h₂ : u.addr i + X.height i ≤ upper X a i := by exact_mod_cast (hw.range i hi).2
    have h₃ := le_add_of_nonneg_right (a := u.addr i) (X.pos i).le
    exact ⟨hf _ h' _ h₁ (h₃.trans h₂),hf _ h' _ (h₁.trans h₃) h₂⟩
  have hew : T.Walk es.head? none es := he.encode hg
  obtain ⟨ys,hy,hy',hq⟩ := Tape.table_bound (z := 0)
    List.mem_cons_self hew (fun _ _ => le_rfl) hn
  obtain ⟨hh,_⟩ := Tape.table_spec hy
  rw [hy'] at hh
  have ht : (course X).Journey (node X a l) (node X a r) ys := by
    rw [← he.commit]; exact Map.decode hh
  have he'' := assemble ht (nonempty ht h) (all := all)
    (fun _ hi => (List.mem_filter.mp (hh.mem _ hi)).1)
  have hl' : (build ys).l = l := congrArg Prod.fst he''.first
  have hr' : (build ys).r = r := congrArg Prod.fst he''.last
  have hin (i : ι) (hi : i ∈ u.tasks) : (build ys).l ≤ X.start i ∧ X.stop i ≤ (build ys).r := by
    rw [hl',hr']; exact (mem_filter.mp (hs hi)).2
  have hlc : Disjoint (build ys).a.tasks u.tasks :=
    he''.disjoint.symm.mono_right (hs.trans (filter_subset _ _))
  obtain ⟨hv,h₁,h₂,h₃⟩ := attach_spec he''.sound hlc hin (by
    refine ⟨hw.fits,?_⟩
    intro i hi
    have hw' (e : Tile ι) (he : e ∈ ys) :=
      (of_decide_eq_true (List.mem_filter.mp (hh.mem _ he)).2) i hi
    have h₄ := le_add_of_nonneg_right (a := u.addr i) (X.pos i).le
    have hn' := hleg.1 i hi
    have hu := hleg.2.1 i hi
    obtain ⟨hl,hr⟩ := hin i hi
    have h₅ := (he''.free i _ (fun e he h => (hw' e he h).1)).point hl hr hn' (h₄.trans hu)
    have h₆ := (he''.free i _ (fun e he h => (hw' e he h).2)).point hl hr (hn'.trans h₄) hu
    exact ⟨Rat.cast_le.mpr h₅.1,by exact_mod_cast h₆.2⟩)
  refine ⟨_,List.mem_flatMap.mpr ⟨_,he',List.mem_map.mpr ⟨_,hy,rfl⟩⟩,
    hv,h₁.trans he''.first,h₂.trans he''.last,?_⟩
  rw [h₃,he''.pay,← hp]
  exact add_le_add_left hq _

end SAP.Quantitative.Trim.Time
