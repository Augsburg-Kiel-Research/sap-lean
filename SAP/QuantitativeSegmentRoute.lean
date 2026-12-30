/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentTable

@[expose] public section

/-!
# Complete chains and path witnesses

The path chosen by the table has one edge at every slot. Conversely,
if an edge predicate provides compatible witnesses at all slots, the
table may compare against a chain of those witnesses.
-/
namespace SAP.Quantitative.Path.Layers
open Finset Cells
variable {ι E σ : Type} [Fintype ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {D : Layers T E σ} {a b : Option E} {xs : List E} {e f : E}

theorem Chain.same (h : D.Chain a b xs) (he : e ∈ xs) (hf : f ∈ xs)
    (ht : (D.time e).val = (D.time f).val) : e = f := by
  induction xs generalizing a with
  | nil => contradiction
  | cons g xs ih =>
    rcases List.mem_cons.mp he with rfl | he <;>
      rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    · exact (ne_of_lt ((List.pairwise_cons.mp h.ordered).1 f hf) ht).elim
    · exact (ne_of_lt ((List.pairwise_cons.mp h.ordered).1 e (by assumption)) ht.symm).elim
    · exact ih h.2 he hf

theorem Chain.connect (h : D.Chain a b xs) (he : e ∈ xs) (hf : f ∈ xs)
    (ht : (D.time e).val + 1 = (D.time f).val) : D.dst e = D.src f := by
  induction xs generalizing a with
  | nil => contradiction
  | cons g xs ih =>
    have hh := (List.pairwise_cons.mp h.ordered).1
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases List.mem_cons.mp he with rfl | he
      · omega
      · have := hh e he; omega
    rcases List.mem_cons.mp he with rfl | he
    · cases xs with
      | nil => contradiction
      | cons g xs =>
        have he : (D.time e).val + 1 = (D.time g).val := h.2.1.1
        obtain rfl := h.2.same (f := g) (e := f) (by assumption) List.mem_cons_self (ht.symm.trans he)
        exact h.2.1.2 _ rfl _ rfl
    · exact ih h.2 he hf

theorem Chain.nodup (h : D.Chain a b xs) : xs.Nodup :=
  h.ordered.imp (fun hlt eq => hlt.ne (by rw [eq]))

theorem chain_exists (D : Layers T E σ) (P : E → Prop)
    (hf : ∀ t < m, ∃ e, P e ∧ (D.time e).val = t)
    (hc : ∀ e f, P e → P f → (D.time e).val + 1 = (D.time f).val →
      D.dst e = D.src f) :
    ∃ xs, D.Chain none none xs ∧ ∀ e ∈ xs, P e := by
  suffices hh : ∀ d : ℕ, ∀ a, (∀ e ∈ a, P e) → D.start a + d = m →
      ∃ xs, D.Chain a none xs ∧ ∀ e ∈ xs, P e from
    hh m none (by simp) (Nat.zero_add _)
  intro d
  induction d with
  | zero =>
    intro a _ ha
    exact ⟨[],⟨ha,by simp⟩,by simp⟩
  | succ d ih =>
    intro a hp ha
    obtain ⟨e,he,ht⟩ := hf (D.start a) (by omega)
    obtain ⟨xs,hx,hs⟩ := ih (some e) (by simpa) (by
      change (D.time e).val + 1 + d = m; omega)
    refine ⟨e::xs,⟨⟨ht.symm,?_⟩,hx⟩,List.forall_mem_cons.mpr ⟨he,hs⟩⟩
    intro f hfa g hg
    obtain rfl := Option.some.inj hg
    have hu := hp _ hfa
    obtain rfl : a = some f := hfa
    exact hc f _ hu he ht.symm

variable [DecidableEq E]

def tags (D : Layers T E σ) := (D.edges.toFinset.image D.tag).sort (· ≤ ·)

theorem mem_tags (n : ℤ) : n ∈ D.tags ↔ ∃ e, D.tag e = n := by
  simp [tags,D.all]

theorem solved (D : Layers T E σ) [LinearOrder ι] [DecidableEq σ]
    (hl : ∀ e, 0 ≤ Rows.Bands.lo X (D.tag e)) :
    (∀ x ∈ D.solve D.tags, D.Correct none none D.tags D.tags x) ∧
    ∀ es r s, D.Comparison none none D.tags es r s → ∀ ρ, Rate X r s ρ →
      ∃ x ∈ D.solve D.tags, D.weight es + ρ * X.value s ≤ D.value x := by
  refine D.solve_spec _ (sortedLT_sort _).pairwise ?_
  intro n hn
  obtain ⟨e,rfl⟩ := (mem_tags n).mp hn
  exact hl e

end SAP.Quantitative.Path.Layers
