/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentBand

@[expose] public section

/-!
# Gap rewards and unavailable segments

A missing table entry gets a finite negative price. The price exceeds
the total possible reward of all other terms. A trial of nonnegative
score can therefore join every advertised gap.
-/
namespace SAP.Quantitative.Path.Layers
open Finset Cells Rows
variable {ι E σ : Type} [Fintype ι] {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (D : Layers T E σ)

abbrev Table (ι E : Type) := Option E → Option E → Option (Solution ι E)
def empty (ι E : Type) : Solution ι E := ⟨[],Instance.skip⟩

def penalty (X : Instance ι) (m : ℕ) := ((m:ℚ)+2)*((m:ℚ)+2)*X.value univ + 1

def price (g : Table ι E) (a b : Option E) :=
  (g a b).elim (-(penalty X m)) D.value

def Safe (l : List ℤ) (g : Table ι E) :=
  ∀ a b, ∀ x ∈ g a b, D.Correct a b l l x

variable [LinearOrder ι] (g : Table ι E)

def fill : Option E → Option E → List E → Solution ι E
  | a,b,[] => (g a b).getD (empty ι E)
  | a,b,e::es => bridge ((g a (some e)).getD (empty ι E)) e (fill (some e) b es)

variable {D g} {a b : Option E} {l : List ℤ} {n : ℤ} {es : List E}

omit [LinearOrder ι] in
theorem Safe.price_bound (hg : D.Safe l g) (a b : Option E) :
    D.price g a b ≤ (m+1:ℚ)*X.value univ := by
  cases he : g a b with
  | none =>
    rw [price,he]
    change -(penalty X m) ≤ _
    have hv := X.value_nonneg univ
    exact (neg_nonpos.mpr (by unfold penalty; positivity)).trans (by positivity)
  | some x =>
    rw [price,he]
    exact (hg a b x he).bound.2

theorem dichotomy (hg : D.Safe l g) (a b : Option E)
    (ht : ∀ e ∈ es, D.tag e = n) :
    (D.Correct a b (n::l) l (fill g a b es) ∧
      D.value (fill g a b es) = D.credit (D.price g) a b es ∧ es ⊆ (fill g a b es).route) ∨
    D.credit (D.price g) a b es ≤ -(penalty X m) +
      es.length * (((m:ℚ)+2)*X.value univ) := by
  induction es generalizing a with
  | nil =>
    cases he : g a b with
    | none => right; simp [credit,price,he]
    | some x =>
      left
      rw [fill,credit,price,he]
      exact ⟨(hg _ _ _ he).weaken n,rfl,List.nil_subset _⟩
  | cons e es ih =>
    have hh := D.reward e
    have h₁ := hg.price_bound a (some e)
    have h₂ : D.tag e ∈ n::l := List.mem_cons.mpr (Or.inl (ht _ List.mem_cons_self))
    rw [List.length_cons,Nat.cast_succ,credit]
    rcases ih (some e) (fun f hf => ht f (List.mem_cons_of_mem _ hf)) with ⟨hr,he,hs⟩ | he
    · cases h : g a (some e) with
      | none =>
        right
        rw [price,h]
        change -(penalty X m) + _ + _ ≤ _
        have hv : 0 ≤ (es.length:ℚ)*(((m:ℚ)+2)*X.value univ) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (X.value_nonneg _))
        linarith only [hr.bound.2,he,hh.2,hv]
      | some x =>
        left
        obtain ⟨h₃,h₄⟩ := bridge_spec ((hg _ _ x h).weaken n) hr h₂
        rw [fill,price,h]
        refine ⟨h₃,h₄.trans (by rw [he]; rfl),?_⟩
        intro f hf
        exact List.mem_append_right _ (List.mem_cons.mpr ((List.mem_cons.mp hf).imp_right (fun k => hs k)))
    · right
      linarith only [hh.2,h₁,he]

omit [LinearOrder ι] in
theorem ordered_length (D : Layers T E σ) {g : Costs E}
    (h : (D.program a b n g).Ordered es) : es.length ≤ m := by
  have hn : (es.map D.time).Nodup := by
    have hp : (es.map D.time).Pairwise (fun i j => i.val < j.val) :=
      List.pairwise_map.mpr h.2
    exact hp.imp (fun h eq => h.ne (congrArg Fin.val eq))
  have hl := hn.length_le_of_subset (show es.map D.time ⊆ List.finRange m from
    fun _ _ => List.mem_finRange _)
  simpa only [List.length_map,List.length_finRange] using hl

theorem feasible (hg : D.Safe l g) (hi : ∀ k ∈ l, n < k) {u : Slots.Result ι E}
    (hu : Slots.Trial.Valid T (D.program a b n (D.price g)) (Bands.lo X n) (Bands.size n) u)
    (hv : 0 ≤ Slots.Trial.score X (D.program a b n (D.price g)) u) :
    D.Correct a b (n::l) (n::l) (attach (fill g a b u.marks) u) ∧
    D.value (attach (fill g a b u.marks) u) =
      Slots.Trial.score X (D.program a b n (D.price g)) u := by
  have he : Slots.Trial.score X (D.program a b n (D.price g)) u =
      D.credit (D.price g) a b u.marks + X.value u.body.tasks := by
    rw [Slots.Trial.score,D.credit_eq]; rfl
  rcases dichotomy (es := u.marks) hg a b
      (fun e hm => of_decide_eq_true (hu.ordered.1 e hm)) with ⟨hr,hv',hs⟩ | hh
  · obtain ⟨hc,eq⟩ := attach_spec hr hi hu hs
    exact ⟨hc,by rw [eq,hv',he]⟩
  have hp := X.value_nonneg univ
  have hl := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (ordered_length D hu.ordered))
    (mul_nonneg (by positivity : 0 ≤ (m:ℚ)+2) hp)
  unfold penalty at hh
  exfalso
  linarith only [hh,hl,hv,he,X.value_mono (subset_univ u.body.tasks),hp,
    mul_nonneg (Nat.cast_nonneg m) hp]

end SAP.Quantitative.Path.Layers
