/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentJoin

@[expose] public section

/-!
# Attaching a band to its higher-level segments

A task added to the current band reaches a marked edge. Every task
in a higher band avoids that edge, preventing repeated labels even
when several bands have identical permission predicates.
-/
namespace SAP.Quantitative.Path.Layers
open Finset Cells Rows
variable {ι E σ : Type} [Fintype ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (D : Layers T E σ)

abbrev Costs (E : Type) := Option E → Option E → ℚ

def program (a b : Option E) (n : ℤ) (g : Costs E) : Slots.Trial ι E m where
  choices := D.edges
  all := D.all
  time := D.time
  allow e := decide (D.tag e = n)
  permit i := D.permit i && decide (D.Inside a b i)
  gain := D.gain
  gap u v := g (u.or a) (v.or b)

def credit (g : Costs E) : Option E → Option E → List E → ℚ
  | a,b,[] => g a b
  | a,b,e::es => g a (some e) + D.gain e + credit g (some e) b es

theorem credit_eq (a b : Option E) (n : ℤ) (g : Costs E) (s : Option E) (es : List E) :
    (D.program a b n g).prize s es = D.credit g (s.or a) b es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [Slots.Trial.prize,credit,ih]; rfl

variable {D} {a b : Option E} {g : Costs E} {n : ℤ} {l : List ℤ}
    {x : Solution ι E} {u : Slots.Result ι E} {i : ι}

theorem current_min (hx : D.Correct a b (n::l) l x) (hi : ∀ k ∈ l, n < k)
    (hu : Slots.Trial.Valid T (D.program a b n g) (Bands.lo X n) (Bands.size n) u)
    (hs : u.marks ⊆ x.route) (hm : i ∈ u.body.tasks) :
    D.permit i = true ∧ D.Inside a b i ∧ D.MinAt x.route i n := by
  obtain ⟨hp,e,he,ht⟩ := hu.permission i hm
  obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hp
  refine ⟨hp,of_decide_eq_true hq,⟨⟨e,hs he,ht,of_decide_eq_true (hu.ordered.1 e he)⟩,?_⟩⟩
  intro f hf _
  rcases List.mem_cons.mp (hx.levels _ hf) with h | h
  · exact h.ge
  · exact (hi _ h).le

variable [LinearOrder ι]

def attach (x : Solution ι E) (u : Slots.Result ι E) : Solution ι E :=
  ⟨x.route,combine x.body u.body.tasks u.body.addr⟩

theorem attach_spec (hx : D.Correct a b (n::l) l x) (hi : ∀ k ∈ l, n < k)
    (hu : Slots.Trial.Valid T (D.program a b n g) (Bands.lo X n) (Bands.size n) u)
    (hs : u.marks ⊆ x.route) :
    D.Correct a b (n::l) (n::l) (attach x u) ∧
    D.value (attach x u) = D.value x + X.value u.body.tasks := by
  have hn (i : ι) (hm : i ∈ u.body.tasks) : i ∉ x.body.tasks := by
    intro he
    obtain ⟨_,_,k,hk,hmin,_⟩ := hx.eligible i he
    obtain ⟨e,he,hh,ht⟩ := (current_min hx hi hu hs hm).2.2.hit
    exact (hi _ hk).not_ge ((hmin.min e he hh).trans_eq ht)
  have hc : ∀ j ∈ u.body.tasks, ∃ c, Cells.Free X u.body.addr X.height x.body j c ∧
      u.body.addr c ≤ u.body.addr j ∧
      u.body.addr j + X.height j ≤ u.body.addr c + X.height c := by
    intro j hj
    refine ⟨j,⟨hn _ hj,?_⟩,le_rfl,le_rfl⟩
    intro i he _
    obtain ⟨_,_,k,hk,_,_,ht⟩ := hx.eligible i he
    exact Or.inr ((ht.trans (Bands.sep X (hi _ hk))).trans (hu.bounds j hj).1)
  obtain ⟨hv,hp⟩ := combine_valid hx.valid hu.fit hc
  refine ⟨⟨hx.chain,hx.levels,hv,?_⟩,?_⟩
  · intro j hj
    rcases mem_union.mp hj with h | h
    · obtain ⟨ha,hb,k,hk,hm,ht⟩ := hx.eligible _ h
      have he : (attach x u).body.addr j = x.body.addr j := ite_eq_left h
      rw [he]
      exact ⟨ha,hb,k,List.mem_cons_of_mem _ hk,hm,ht⟩
    · have he : (attach x u).body.addr j = u.body.addr j := ite_eq_right (hn _ h)
      rw [he]
      obtain ⟨ha,hb,hm⟩ := current_min hx hi hu hs h
      exact ⟨ha,hb,n,List.mem_cons_self,hm,hu.bounds _ h⟩
  · unfold value attach
    rw [hp,add_assoc]

end SAP.Quantitative.Path.Layers
