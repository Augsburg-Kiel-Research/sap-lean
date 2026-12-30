/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentGap

@[expose] public section

/-!
# Splitting the comparison at a least-level mark

Every job with a larger minimum is entirely before or after the marked
slot. Its old attaining mark remains inside the corresponding segment.
-/
namespace SAP.Quantitative.Path.Layers
open Finset Cells Rows
variable {ι E σ : Type} [Fintype ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (D : Layers T E σ)

structure Comparison (a b : Option E) (l : List ℤ) (es : List E)
    (r : Answer ι) (s : Finset ι) : Prop where
  chain : D.Chain a b es
  tags : ∀ e ∈ es, D.tag e ∈ l
  load : Load X r s
  small : ∀ i ∈ s, 4*X.height i ≤ width X r i
  jobs : ∀ i ∈ s, D.permit i = true ∧ D.Inside a b i ∧ D.MinAt es i (Bands.bucket X r i)

def Rate (X : Instance ι) (r : Answer ι) (s : Finset ι) (ρ : ℚ) : Prop :=
  ρ = 1/3216 ∨ (ρ = 1 - Bands.ε ∧ Bands.Spread X r s)

omit [Fintype ι] in
theorem Rate.restrict {r : Answer ι} {s u : Finset ι} {ρ : ℚ}
    (h : Rate X r s ρ) (hs : u ⊆ s) : Rate X r u ρ :=
  h.imp_right fun h => ⟨h.1,h.2.restrict hs⟩

omit [Fintype ι] in
theorem Rate.nonneg {r : Answer ι} {s : Finset ι} {ρ : ℚ}
    (h : Rate X r s ρ) : 0 ≤ ρ := by
  rcases h with rfl | ⟨rfl,_⟩ <;> norm_num [Bands.ε]

def Complete (l : List ℤ) (g : Table ι E) :=
  ∀ a b es r s, D.Comparison a b l es r s → ∀ ρ, Rate X r s ρ →
    ∃ x ∈ g a b, D.weight es + ρ * X.value s ≤ D.value x

def marked (n : ℤ) (es : List E) := es.filter (fun e => decide (D.tag e = n))

variable {D} {a b : Option E} {l : List ℤ} {es xs ys : List E}
    {r : Answer ι} {s u : Finset ι} {n : ℤ} {e : E} {i : ι}

theorem mem_marked : e ∈ D.marked n es ↔ e ∈ es ∧ D.tag e = n := by simp [marked]

theorem Comparison.restrict (h : D.Comparison a b l es r s) (hu : u ⊆ s) :
    D.Comparison a b l es r u :=
  ⟨h.chain,h.tags,h.load.restrict hu,fun _ hi => h.small _ (hu hi),fun _ hi => h.jobs _ (hu hi)⟩

theorem Comparison.level (h : D.Comparison a b l es r s) (hi : i ∈ s) :
    Bands.bucket X r i ∈ l := by
  obtain ⟨e,he,_,hh⟩ := (h.jobs i hi).2.2.hit
  exact hh ▸ h.tags e he

theorem Comparison.no_marks (h : D.Comparison a b (n::l) es r s)
    (hn : ∀ f ∈ es, D.tag f ≠ n) : D.Comparison a b l es r s :=
  ⟨h.chain,fun f hf => (List.mem_cons.mp (h.tags _ hf)).resolve_left (hn f hf),
    h.load,h.small,h.jobs⟩

theorem Comparison.split (h : D.Comparison a b (n::l) (xs ++ e::ys) r s)
    (he : D.tag e = n) (hl : ∀ f ∈ xs, D.tag f ≠ n)
    (hu : ∀ i ∈ s, n < Bands.bucket X r i) :
    ∃ left right, D.Comparison a (some e) l xs r left ∧
      D.Comparison (some e) b (n::l) ys r right ∧
      X.value left + X.value right = X.value s ∧ left ⊆ s ∧ right ⊆ s := by
  obtain ⟨hx,hy⟩ := h.chain.parts
  let f (i : ι) := T.last i < (D.time e).val
  let left := s.filter f
  let right := s.filter (fun i => ¬ f i)
  have ls : left ⊆ s := filter_subset _ _
  have rs : right ⊆ s := filter_subset _ _
  have hn (i : ι) (hi : i ∈ s) : ¬ D.Hits i e :=
    fun ht => (hu i hi).not_ge (((h.jobs _ hi).2.2.min e
      (List.mem_append_right _ List.mem_cons_self) ht).trans_eq he)
  refine ⟨left,right,⟨hx,?_,h.load.restrict ls,fun i hi => h.small _ (ls hi),?_⟩,
    ⟨hy,?_,h.load.restrict rs,fun i hi => h.small _ (rs hi),?_⟩,
    sum_filter_add_sum_filter_not _ _ _,ls,rs⟩
  · intro j hj
    exact (List.mem_cons.mp (h.tags _ (List.mem_append_left _ hj))).resolve_left (hl _ hj)
  · intro i hi
    obtain ⟨hp,hq,hm⟩ := h.jobs i (ls hi)
    have ht : T.last i < (D.time e).val := (mem_filter.mp hi).2
    refine ⟨hp,⟨hq.1,ht⟩,⟨?_,fun j hj => hm.min _ (List.mem_append_left _ hj)⟩⟩
    obtain ⟨j,hj,hc,hd⟩ := hm.hit
    refine ⟨j,?_,hc,hd⟩
    rcases List.mem_append.mp hj with hh|hh
    · exact hh
    rcases List.mem_cons.mp hh with rfl|hh
    · exact (hn _ (ls hi) hc).elim
    have hh' : (D.time e).val < (D.time j).val := (hy.range hh).1
    exact ((ht.trans hh').not_ge hc.2).elim
  · exact fun _ hj => h.tags _ (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  · intro i hi
    obtain ⟨hp,hq,hm⟩ := h.jobs i (rs hi)
    have ht : (D.time e).val < T.first i :=
      lt_of_not_ge (fun h' => hn _ (rs hi) ⟨h',le_of_not_gt (mem_filter.mp hi).2⟩)
    refine ⟨hp,⟨ht,hq.2⟩,⟨?_,fun j hj => hm.min _
      (List.mem_append_right _ (List.mem_cons_of_mem _ hj))⟩⟩
    obtain ⟨j,hj,hc,hd⟩ := hm.hit
    refine ⟨j,?_,hc,hd⟩
    rcases List.mem_append.mp hj with hh|hh
    · have hh' : (D.time j).val < (D.time e).val := (hx.range hh).2
      exact ((hh'.trans ht).not_ge hc.1).elim
    rcases List.mem_cons.mp hh with rfl|hh
    · exact (hn _ (rs hi) hc).elim
    · exact hh

theorem first_mark (D : Layers T E σ) (n : ℤ) (es : List E) :
    ((∀ f ∈ es, D.tag f ≠ n) ∧ D.marked n es = []) ∨
    ∃ xs e ys, es = xs ++ e::ys ∧ D.tag e = n ∧
      (∀ f ∈ xs, D.tag f ≠ n) ∧ D.marked n es = e :: D.marked n ys := by
  induction es with
  | nil => exact Or.inl ⟨by simp,rfl⟩
  | cons e es ih =>
    by_cases h : D.tag e = n
    · exact Or.inr ⟨[],e,es,rfl,h,by simp,by simp [marked,h]⟩
    have he : D.marked n (e::es) = D.marked n es := by simp [marked,h]
    rcases ih with ⟨hn,hf⟩ | ⟨xs,f,ys,rfl,hf,hl,hr⟩
    · exact Or.inl ⟨by simp [h]; exact hn,he.trans hf⟩
    exact Or.inr ⟨e::xs,f,ys,rfl,hf,by simp [h]; exact hl,he.trans hr⟩

end SAP.Quantitative.Path.Layers
