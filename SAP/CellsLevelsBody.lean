/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsLevels

@[expose] public section

/-!
# Reconstructing the stored assignments

Two consecutive runs occupy disjoint times. At a single level the
witness tests exclude any task already taken at a higher level even
when its lifetime never reaches an ordinary slot of the current level.
-/
namespace SAP.Cells.Levels
open Finset Quantitative.Path.Sweep

variable {ι σ E : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {P : Sweep ι σ E m} {L : Level T E} {ls : List (Level T E)}
    {xs ys : List E} {i j : ι} {a b : Answer ι}

theorem contained (h : xs ⊆ ys) (hi : Window.Inside T (xs.map P.time) i) :
    Window.Inside T (ys.map P.time) i :=
  fun t ht => List.map_subset _ h (hi t ht)

theorem inside_edge (hh : (ys.map P.time).Nodup) (h : xs ⊆ ys)
    (hi : Window.Inside T (xs.map P.time) i) (e : E) (he : e ∈ ys)
    (here : Here T i (P.time e).val) : e ∈ xs := by
  obtain ⟨f,hf,heq⟩ := List.mem_map.mp (hi (P.time e) here)
  exact List.inj_on_of_nodup_map hh (h hf) he heq ▸ hf

theorem Level.Permits.extend {c : Fin L.k} (hp : L.Permits P i c xs)
    (hh : (ys.map P.time).Nodup) (h : xs ⊆ ys) (hi : Window.Inside T (xs.map P.time) i) :
    L.Permits P i c ys := by
  refine ⟨hp.1,?_,fun e he here => hp.2.2 _ (inside_edge hh h hi _ he here) here⟩
  intro j
  obtain ⟨e,he,ht⟩ := hp.2.1 j
  exact ⟨e,h he,ht⟩

theorem Level.Permits.restrict {c : Fin L.k} (hp : L.Permits P i c ys)
    (hh : (ys.map P.time).Nodup) (h : xs ⊆ ys) (hi : Window.Inside T (xs.map P.time) i) :
    L.Permits P i c xs := by
  refine ⟨hp.1,?_,fun e he => hp.2.2 _ (h he)⟩
  intro j
  obtain ⟨e,he,ht,h₁⟩ := hp.2.1 j
  exact ⟨e,inside_edge hh h hi _ he h₁,ht,h₁⟩

theorem Body.extend (ha : Body P ls xs a) (hh : (ys.map P.time).Nodup) (h : xs ⊆ ys) :
    Body P ls ys a := by
  refine ⟨ha.valid,fun _ hi => contained h (ha.inside _ hi),?_⟩
  intro i hi
  obtain ⟨l,hl,c,hp,hb⟩ := ha.has _ hi
  exact ⟨l,hl,c,hp.extend hh h (ha.inside _ hi),hb⟩

theorem simultaneous (T : Schedule X m) (hm : X.Meet i j) :
    ∃ t : Fin m, Here T i t.val ∧ Here T j t.val := by
  obtain ⟨h₁,h₂⟩ := (Quantitative.Path.Board.meet_iff T i j).mpr hm
  exact ⟨⟨max (T.first i) (T.first j),(max_le (T.length i) h₂).trans_lt (T.ends _)⟩,
    ⟨le_max_left _ _,max_le (T.length _) h₂⟩,le_max_right _ _,max_le h₁ (T.length _)⟩

theorem apart (hh : ((xs++ys).map P.time).Nodup) (hi : Window.Inside T (xs.map P.time) i)
    (hj : Window.Inside T (ys.map P.time) j) : ¬ X.Meet i j := by
  intro h
  obtain ⟨t,ht,hu⟩ := simultaneous T h
  rw [List.map_append] at hh
  exact (List.nodup_append.mp hh).2.2 _ (hi _ ht) _ (hj _ hu) rfl

theorem Body.empty (P : Sweep ι σ E m) (ls : List (Level T E)) (es : List E) :
    Body P ls es Instance.skip :=
  ⟨X.skip_valid,by simp [Instance.skip],by simp [Instance.skip]⟩

variable [DecidableEq ι]

def join (a b : Answer ι) := combine a b.tasks b.addr

theorem Body.append (ha : Body P ls xs a) (hb : Body P ls ys b)
    (hh : ((xs++ys).map P.time).Nodup) :
    Body P ls (xs++ys) (join a b) ∧
    X.value (join a b).tasks = X.value a.tasks + X.value b.tasks := by
  have ne (i) (hi : i ∈ b.tasks) (j) (hj : j ∈ a.tasks) : ¬ X.Meet i j :=
    fun h => apart hh (ha.inside _ hj) (hb.inside _ hi) (X.meet_symm h)
  have no (i) (hi : i ∈ b.tasks) : i ∉ a.tasks :=
    fun h => ne i hi _ h ⟨X.valid _,X.valid _⟩
  obtain ⟨hv,he⟩ := combine_valid (lo := b.addr) (w := X.height) ha.valid hb.valid
    (fun i hi => ⟨i,⟨no i hi,fun j hj h => (ne i hi j hj h).elim⟩,le_rfl,le_rfl⟩)
  have h₁ := ha.extend hh (fun _ hx => List.mem_append_left _ hx)
  have h₂ := hb.extend hh (fun _ hx => List.mem_append_right _ hx)
  refine ⟨⟨hv,fun i hi => (mem_union.mp hi).elim (h₁.inside i) (h₂.inside i),?_⟩,he⟩
  intro i hi
  rcases mem_union.mp hi with h|h
  · rw [show (join a b).addr i = a.addr i by simp [join,combine,h]]
    exact h₁.has _ h
  · rw [show (join a b).addr i = b.addr i by simp [join,combine,no i h]]
    exact h₂.has _ h

theorem Body.promote (ha : Body P ls xs a) (hb : Body P [L] xs b) (hc : Compatible P L ls) :
    Body P (L::ls) xs (join a b) ∧
    X.value (join a b).tasks = X.value a.tasks + X.value b.tasks := by
  have whereB (i) (hi : i ∈ b.tasks) : L.Has P xs i (b.addr i) := by
    obtain ⟨l,hl,h⟩ := hb.has _ hi
    rwa [← List.mem_singleton.mp hl]
  have no (i) (hi : i ∈ b.tasks) : i ∉ a.tasks := by
    intro h
    obtain ⟨u,hu,d,hd,_⟩ := ha.has _ h
    obtain ⟨c,hc',_⟩ := whereB _ hi
    exact (hc u hu).2 _ _ _ _ hc' hd
  have hfree (i) (hi : i ∈ b.tasks) :
      ∃ c, Free X L.lo L.width a i c ∧ L.lo c ≤ b.addr i ∧
        b.addr i + X.height i ≤ L.lo c + L.width c := by
    obtain ⟨c,_,hb⟩ := whereB _ hi
    refine ⟨c,⟨no i hi,?_⟩,hb⟩
    intro j hj _
    obtain ⟨u,hu,d,_,hl,ht⟩ := ha.has _ hj
    exact ((hc _ hu).1 c d).imp (·.trans hl) (ht.trans ·)
  obtain ⟨hv,he⟩ := combine_valid ha.valid hb.valid hfree
  refine ⟨⟨hv,fun i hi => (mem_union.mp hi).elim (ha.inside i) (hb.inside i),?_⟩,he⟩
  intro i hi
  rcases mem_union.mp hi with h|h
  · rw [show (join a b).addr i = a.addr i by simp [join,combine,h]]
    obtain ⟨u,hu,hh⟩ := ha.has _ h
    exact ⟨u,List.mem_cons_of_mem _ hu,hh⟩
  · rw [show (join a b).addr i = b.addr i by simp [join,combine,no i h]]
    exact ⟨L,List.mem_cons_self,whereB _ h⟩

end SAP.Cells.Levels
