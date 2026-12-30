/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentSplit

@[expose] public section

/-!
# One level of the dynamic program

The reference path splits into marks at the current level and intervening
higher-level segments. Their rewards enter the marked trial exactly once.
An entry is retained precisely when its score is nonnegative.
-/
namespace SAP.Quantitative.Path.Layers
open Finset Cells Rows
variable {ι E σ : Type} [Fintype ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {D : Layers T E σ} {g : Table ι E} {a b : Option E} {n : ℤ} {l : List ℤ}
    {es : List E} {r : Answer ι} {s : Finset ι} {ρ : ℚ}

theorem Complete.price_le (hg : D.Complete l g) (h : D.Comparison a b l es r s)
    (hr : Rate X r s ρ) :
    D.weight es + ρ * X.value s ≤ D.price g a b := by
  obtain ⟨x,hx,he⟩ := hg a b es r s h ρ hr
  rw [price,show g a b = some x from hx]
  exact he

theorem Complete.gaps (hg : D.Complete l g) (h : D.Comparison a b (n::l) es r s)
    (hu : ∀ i ∈ s, n < Bands.bucket X r i) (hs : Rate X r s ρ) :
    D.weight es + ρ * X.value s ≤ D.credit (D.price g) a b (D.marked n es) := by
  suffices hh : ∀ d : ℕ, es.length < d →
      D.weight es + ρ * X.value s ≤ D.credit (D.price g) a b (D.marked n es) from
    hh _ (Nat.lt_succ_self _)
  intro d
  induction d generalizing es a s with
  | zero => intro he; omega
  | succ d ih =>
    intro he
    rcases first_mark D n es with ⟨hm,hz⟩ | ⟨xs,e,ys,rfl,ht,hl,hr⟩
    · rw [hz,credit]
      exact hg.price_le (h.no_marks hm) hs
    obtain ⟨u,v,hx,hy,hv,hus,hvs⟩ := h.split ht hl hu
    have hu' := hg.price_le hx (hs.restrict hus)
    have hv' := ih hy (fun i hi => hu _ (hvs hi)) (hs.restrict hvs)
      (by rw [List.length_append,List.length_cons] at he; omega)
    rw [hr,credit,← hv,mul_add]
    have hw : D.weight (xs ++ e::ys) = D.weight xs + (D.gain e + D.weight ys) := by
      simp only [weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    linarith only [hu',hv',hw]

variable [LinearOrder ι] [DecidableEq E] (D)

def next (n : ℤ) (hn : 0 ≤ Bands.lo X n) (g : Table ι E) (a b : Option E) :=
  let P := D.program a b n (D.price g)
  let u := Slots.Trial.band T P hn
  if 0 ≤ Slots.Trial.score X P u then some (attach (fill g a b u.marks) u) else none

variable {D}
attribute [local irreducible] Slots.Trial.band

theorem Safe.next (hg : D.Safe l g) (hn : 0 ≤ Bands.lo X n)
    (hi : ∀ k ∈ l, n < k) : D.Safe (n::l) (D.next n hn g) := by
  intro a b x hx
  unfold Layers.next at hx
  dsimp only at hx
  split at hx
  next hm =>
    obtain rfl := Option.some.inj hx
    exact (feasible hg hi (Slots.Trial.band_spec T _ hn).1 hm).1
  next => contradiction

theorem Complete.next (hg : D.Complete l g) (hs : D.Safe l g)
    (hn : 0 ≤ Bands.lo X n) (hi : ∀ k ∈ l, n < k) :
    D.Complete (n::l) (D.next n hn g) := by
  intro a b es r s h ρ hr
  let P := D.program a b n (D.price g)
  let u := s.filter (fun i => Bands.bucket X r i = n)
  let v := s.filter (fun i => Bands.bucket X r i ≠ n)
  have su : u ⊆ s := filter_subset _ _
  have sv : v ⊆ s := filter_subset _ _
  have hu : ∀ i ∈ v, n < Bands.bucket X r i := fun i hm =>
    hi _ ((List.mem_cons.mp (h.level (sv hm))).resolve_left (mem_filter.mp hm).2)
  have hv := hg.gaps (h.restrict sv) hu (hr.restrict sv)
  have ho : P.Ordered (D.marked n es) :=
    ⟨fun _ he => decide_eq_true (mem_marked.mp he).2,h.chain.ordered.filter _⟩
  have hp (i : ι) (hm : i ∈ u) : Slots.Trial.Eligible T P (D.marked n es) i := by
    obtain ⟨hp,hq,hw⟩ := h.jobs i (su hm)
    obtain ⟨e,he,hc,hd⟩ := hw.hit
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hp,decide_eq_true hq⟩,e,
      mem_marked.mpr ⟨he,hd.trans (mem_filter.mp hm).2⟩,hc⟩
  have hc : P.prize none (D.marked n es) + ρ * X.value u ≤
      Slots.Trial.score X P (Slots.Trial.band T P hn) := by
    rcases hr with rfl | ⟨rfl,hsp⟩
    · rw [one_div,mul_comm,← div_eq_mul_inv]
      exact Slots.Trial.band_gain T hn ho hp (h.load.restrict su)
        (fun _ hm => (mem_filter.mp hm).2) (fun i hm => h.small _ (su hm))
    · have hq := (Slots.Trial.solve_spec T P _ _ (Bands.ε/32) (Slots.Trial.small_board T hn)
        (by norm_num [Bands.ε]) (by norm_num [Bands.ε])).2 _ ho _ (hsp.fractional n)
        (fun i _ hi => hp _ (mem_filter.mpr (Bands.mass_pos.mp hi)))
      rw [Bands.mass_value] at hq
      change _ + _ * X.value u ≤ Slots.Trial.score X P (Slots.Trial.tinyTrial T P hn) at hq
      refine le_trans ?_ (Slots.Trial.band_spec T P hn).2.1
      unfold Bands.ε at *
      linarith only [hq,X.value_nonneg u]
  have he : P.prize none (D.marked n es) = D.credit (D.price g) a b (D.marked n es) :=
    D.credit_eq _ _ _ _ _ _
  have hvu : X.value u + X.value v = X.value s := sum_filter_add_sum_filter_not _ _ _
  have bound : D.weight es + ρ * X.value s ≤ Slots.Trial.score X P (Slots.Trial.band T P hn) :=
    by rw [← hvu,mul_add]; linarith only [hc,hv,he]
  have hpos := (add_nonneg h.chain.bounded.1
    (mul_nonneg hr.nonneg (X.value_nonneg s))).trans bound
  obtain ⟨_,eq⟩ := feasible hs hi (Slots.Trial.band_spec T P hn).1 hpos
  refine ⟨_,?_,bound.trans_eq eq.symm⟩
  unfold Layers.next
  exact ite_eq_left hpos

end SAP.Quantitative.Path.Layers
