/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentStep

@[expose] public section

/-!
# Tabulating the layered path solver

Each level materializes all pairs of segment boundaries. The previous
level only enters through lookups in this finite table.
-/
namespace SAP.Quantitative.Path.Layers
open Finset Cells Rows
variable {ι E σ : Type} [Fintype ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (D : Layers T E σ)

abbrev Key (E : Type) := Option E × Option E
abbrev Row (ι E : Type) := List (Key E × Option (Solution ι E))

def keys : List (Key E) :=
  let slots := none :: D.edges.map some
  slots ×ˢ slots

def store (g : Table ι E) : Row ι E := D.keys.map (fun p => (p,g p.1 p.2))

theorem count (g : Table ι E) :
    (D.store g).length = (D.edges.length + 1)^2 := by
  unfold store keys Key
  dsimp only
  rw [List.length_map,List.length_product,List.length_cons,List.length_map,pow_two]

variable [DecidableEq E]

def read (r : Row ι E) : Table ι E := fun a b => (r.lookup (a,b)).getD none

theorem read_store (g : Table ι E) : read (D.store g) = g := by
  funext a b
  have ha (e : Option E) : e ∈ none :: D.edges.map some := by
    cases e <;> simp [D.all]
  have hk : (a,b) ∈ D.keys := List.mem_product.mpr ⟨ha a,ha b⟩
  unfold store
  revert hk
  induction D.keys with
  | nil => simp
  | cons p l ih =>
    intro hk
    by_cases h : (a,b) = p
    · simp [read,← h]
    · have he := ih ((List.mem_cons.mp hk).resolve_left h)
      simpa [read,List.lookup_cons,beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr (Ne.symm h)] using he

variable [DecidableEq σ]

def base : Table ι E := fun a b => if D.Adj a b then some (empty ι E) else none

omit [DecidableEq E] in
theorem base_spec : D.Safe [] D.base ∧ D.Complete [] D.base := by
  constructor
  · intro a b x hx
    unfold base at hx
    split at hx
    next hm =>
      obtain rfl := Option.some.inj hx
      exact ⟨hm,by simp [empty],X.skip_valid,by simp [empty,Instance.skip]⟩
    next => contradiction
  · intro a b es r s h ρ _
    have hes : es = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ he =>
      List.not_mem_nil (h.tags _ he)
    have hss : s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hi =>
      List.not_mem_nil (h.level hi)
    subst es s
    exact ⟨empty ι E,ite_eq_left (show D.Adj a b from h.chain),
      by simp [value,empty,Instance.skip,Instance.value]⟩

variable [LinearOrder ι]

def compile : List ℤ → Row ι E
  | [] => D.store D.base
  | n::l =>
    if hn : 0 ≤ Bands.lo X n then
      let prev := compile l
      D.store (D.next n hn (read prev))
    else []

theorem compile_spec (l : List ℤ) (ho : l.Pairwise (· < ·))
    (hl : ∀ n ∈ l, 0 ≤ Bands.lo X n) :
    D.Safe l (read (D.compile l)) ∧ D.Complete l (read (D.compile l)) := by
  induction l with
  | nil => rw [compile,read_store]; exact D.base_spec
  | cons n l ih =>
    obtain ⟨hi,hh⟩ := List.pairwise_cons.mp ho
    have hn := hl n List.mem_cons_self
    obtain ⟨hs,hc⟩ := ih hh (fun k hk => hl _ (List.mem_cons_of_mem _ hk))
    rw [compile,dite_eq_left hn,read_store]
    exact ⟨hs.next hn hi,hc.next hs hn hi⟩

def solve (l : List ℤ) : Option (Solution ι E) :=
  read (D.compile l) none none

theorem solve_spec (l : List ℤ) (ho : l.Pairwise (· < ·))
    (hl : ∀ n ∈ l, 0 ≤ Bands.lo X n) :
    (∀ x ∈ D.solve l, D.Correct none none l l x) ∧
    ∀ es r s, D.Comparison none none l es r s → ∀ ρ, Rate X r s ρ →
      ∃ x ∈ D.solve l, D.weight es + ρ * X.value s ≤ D.value x := by
  obtain ⟨hs,hc⟩ := D.compile_spec l ho hl
  exact ⟨hs none none,hc none none⟩

end SAP.Quantitative.Path.Layers
