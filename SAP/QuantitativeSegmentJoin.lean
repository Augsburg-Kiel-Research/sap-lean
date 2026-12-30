/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegment

@[expose] public section

/-!
# Joining adjacent segments

A solution records the path and its selected small bodies. Each body
must reach a mark at its own level and avoid all smaller levels.
Segments on opposite sides of a marked slot have disjoint lifetimes.
-/
namespace SAP.Quantitative.Path.Layers
open Finset Cells Rows
variable {ι E σ : Type} [Fintype ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (D : Layers T E σ)

structure Solution (ι E : Type) where
  route : List E
  body : Answer ι

def value (x : Solution ι E) := D.weight x.route + X.value x.body.tasks

structure MinAt (es : List E) (i : ι) (n : ℤ) : Prop where
  hit : ∃ e ∈ es, D.Hits i e ∧ D.tag e = n
  min : ∀ e ∈ es, D.Hits i e → n ≤ D.tag e

structure Correct (a b : Option E) (tags bodyTags : List ℤ) (x : Solution ι E) : Prop where
  chain : D.Chain a b x.route
  levels : ∀ e ∈ x.route, D.tag e ∈ tags
  valid : X.Valid x.body
  eligible : ∀ i ∈ x.body.tasks, D.permit i = true ∧ D.Inside a b i ∧
    ∃ n ∈ bodyTags, D.MinAt x.route i n ∧ Bands.lo X n ≤ x.body.addr i ∧
      x.body.addr i + X.height i ≤ Bands.lo X n + Bands.size n

variable {D} {a b : Option E} {tags l : List ℤ} {x y : Solution ι E}
    {i : ι} {e : E} {n : ℤ}

theorem Correct.bound (hx : D.Correct a b tags l x) :
    0 ≤ D.value x ∧ D.value x ≤ (m+1:ℚ)*X.value univ := by
  obtain ⟨hl,hu⟩ := hx.chain.bounded
  exact ⟨add_nonneg hl (X.value_nonneg _),by
    rw [value,add_mul,one_mul]; exact add_le_add hu (X.value_mono (subset_univ _))⟩

theorem Correct.weaken (hx : D.Correct a b tags l x) (n : ℤ) :
    D.Correct a b (n::tags) l x :=
  ⟨hx.chain,fun _ he => List.mem_cons_of_mem _ (hx.levels _ he),hx.valid,hx.eligible⟩

theorem MinAt.left (h : D.MinAt x.route i n) (hr : D.Chain (some e) b y.route)
    (hi : D.Inside a (some e) i) : D.MinAt (x.route ++ e::y.route) i n := by
  obtain ⟨f,hf,hm⟩ := h.hit
  refine ⟨⟨f,List.mem_append_left _ hf,hm⟩,?_⟩
  intro f hf hit
  have hh : T.last i < (D.time e).val := hi.2
  rcases List.mem_append.mp hf with u|u
  · exact h.min _ u hit
  rcases List.mem_cons.mp u with rfl|u
  · exact (hh.not_ge hit.2).elim
  · have hh' : (D.time e).val < (D.time f).val := (hr.range u).1
    exact ((hh.trans hh').not_ge hit.2).elim

theorem MinAt.right (h : D.MinAt y.route i n) (hl : D.Chain a (some e) x.route)
    (hi : D.Inside (some e) b i) : D.MinAt (x.route ++ e::y.route) i n := by
  obtain ⟨f,hf,hm⟩ := h.hit
  refine ⟨⟨f,List.mem_append_right _ (List.mem_cons_of_mem _ hf),hm⟩,?_⟩
  intro f hf hit
  have hh : (D.time e).val < T.first i := hi.1
  rcases List.mem_append.mp hf with u|u
  · have hh' : (D.time f).val < (D.time e).val := (hl.range u).2
    exact ((hh'.trans hh).not_ge hit.1).elim
  rcases List.mem_cons.mp u with rfl|u
  · exact (hh.not_ge hit.1).elim
  · exact h.min _ u hit

variable [LinearOrder ι]

def bridge (x : Solution ι E) (e : E) (y : Solution ι E) : Solution ι E :=
  ⟨x.route ++ e::y.route, combine x.body y.body.tasks y.body.addr⟩

theorem bridge_spec (hx : D.Correct a (some e) tags l x) (hy : D.Correct (some e) b tags l y)
    (he : D.tag e ∈ tags) :
    D.Correct a b tags l (bridge x e y) ∧
    D.value (bridge x e y) = D.value x + D.gain e + D.value y := by
  have hh (i : ι) (hi : i ∈ x.body.tasks) (j : ι) (hj : j ∈ y.body.tasks) :
      i ≠ j ∧ ¬ X.Meet i j :=
    (hx.eligible _ hi).2.1.separate (hy.eligible _ hj).2.1
  have hn (i : ι) (hi : i ∈ y.body.tasks) : i ∉ x.body.tasks :=
    fun h => (hh _ h _ hi).1 rfl
  have hc : ∀ j ∈ y.body.tasks, ∃ c, Cells.Free X y.body.addr X.height x.body j c ∧
      y.body.addr c ≤ y.body.addr j ∧
      y.body.addr j + X.height j ≤ y.body.addr c + X.height c := by
    intro j hj
    exact ⟨j,⟨hn _ hj,fun i hi hm => ((hh i hi j hj).2 (X.meet_symm hm)).elim⟩,le_rfl,le_rfl⟩
  obtain ⟨hv,hp⟩ := combine_valid hx.valid hy.valid hc
  refine ⟨⟨hx.chain.append hy.chain,?_,hv,?_⟩,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with u | u
    · exact hx.levels _ u
    rcases List.mem_cons.mp u with rfl | u
    · exact he
    · exact hy.levels _ u
  · intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨hp,hu,n,hn,hm,hb⟩ := hx.eligible _ h
      have hl : T.last i < (D.time e).val := hu.2
      have hr := hy.chain.length
      change (D.time e).val+1 + _ = _ at hr
      have he : (bridge x e y).body.addr i = x.body.addr i := ite_eq_left h
      rw [he]
      exact ⟨hp,⟨hu.1,by omega⟩,n,hn,hm.left hy.chain hu,hb⟩
    · obtain ⟨hp,hu,n,hk,hm,hb⟩ := hy.eligible _ h
      have hr : (D.time e).val < T.first i := hu.1
      have hl := hx.chain.length
      change _ = (D.time e).val at hl
      have he : (bridge x e y).body.addr i = y.body.addr i := ite_eq_right (hn _ h)
      rw [he]
      exact ⟨hp,⟨by omega,hu.2⟩,n,hk,hm.right hx.chain hu,hb⟩
  · unfold value weight bridge
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,hp]
    ring

end SAP.Quantitative.Path.Layers
