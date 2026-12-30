/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlotReserve
public import SAP.QuantitativeRouteMenu

@[expose] public section

/-!
# A single marked dyadic band

The one-cell and lane comparisons share the same mark and gap rewards.
Only the type of small tasks selected changes between trials, so the
profit argument applies to the excess over the reference path reward.
-/
namespace SAP.Quantitative.Path.Slots.Trial
open Finset Cells Rows Rows.Bands
variable {ι E : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (P : Trial ι E m) {n : ℤ}

def score (X : Instance ι) (P : Trial ι E m) (b : Result ι E) :=
  P.prize none b.marks + X.value b.body.tasks

def choose (X : Instance ι) (P : Trial ι E m) (a : Result ι E) : List (Result ι E) → Result ι E
  | [] => a
  | b::bs =>
    let r := choose X P a bs
    if score X P b ≤ score X P r then r else b

theorem choose_spec (a : Result ι E) (bs : List (Result ι E))
    (ha : Valid T P (lo X n) (size n) a)
    (hv : ∀ b ∈ bs, Valid T P (lo X n) (size n) b) :
    let r := choose X P a bs
    Valid T P (lo X n) (size n) r ∧ score X P a ≤ score X P r ∧
      ∀ b ∈ bs, score X P b ≤ score X P r := by
  induction bs with
  | nil => exact ⟨ha,le_rfl,by simp⟩
  | cons b bs ih =>
    obtain ⟨hr,he,hb⟩ := ih (fun c hc => hv c (List.mem_cons_of_mem _ hc))
    simp only [choose]
    split
    next h =>
      exact ⟨hr,he,fun c hc => (List.mem_cons.mp hc).elim (fun e => e.symm ▸ h) (hb c)⟩
    next h =>
      have hh := le_of_not_ge h
      refine ⟨hv _ List.mem_cons_self,he.trans hh,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · exact (hb _ hc).trans hh

theorem small_board (hn : 0 ≤ lo X n) :
    (cells T 1 (fun _ => lo X n) (fun _ => size n)).Bounds :=
  ⟨fun _ => size_pos n,fun _ => hn,fun _ => ceiling X n,
   fun _ _ he => (he (Subsingleton.elim _ _)).elim⟩

theorem strip (hn : 0 ≤ lo X n) (j : ℕ) :
    Lanes X (2^j) (lo X n) (size n / (↑((2:ℕ)^j):ℚ)) := by
  have hp : (0:ℚ) < ((2:ℕ)^j : ℕ) := by positivity
  exact ⟨hn,div_pos (size_pos n) hp,by rw [mul_div_cancel₀ _ hp.ne']; exact ceiling X n⟩

variable [LinearOrder ι] [Fintype ι] [DecidableEq E] (hn : 0 ≤ lo X n)

def tinyTrial :=
  solve T P _ _ (ε/32) (small_board T hn) (by norm_num [ε]) (by norm_num [ε])

def lanesTrial (j : ℕ) := exactLanes T P (strip hn j)

def band :=
  choose X P (tinyTrial T P hn) ((List.range 200).map (lanesTrial T P hn))

attribute [local irreducible] solve exactLanes

theorem band_spec :
    Valid T P (lo X n) (size n) (band T P hn) ∧
    score X P (tinyTrial T P hn) ≤ score X P (band T P hn) ∧
    ∀ j < 200, score X P (lanesTrial T P hn j) ≤ score X P (band T P hn) := by
  have hv := (solve_spec T P _ _ (ε/32) (small_board T hn)
    (by norm_num [ε]) (by norm_num [ε])).1
  have hl : ∀ b ∈ (List.range 200).map (lanesTrial T P hn), Valid T P (lo X n) (size n) b := by
    intro b hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    have hh := (exactLanes_spec T P (strip hn j)).1
    rw [mul_div_cancel₀ _ (by positivity)] at hh
    exact hh
  obtain ⟨hr,hs,hh⟩ := choose_spec T P _ _ hv hl
  exact ⟨hr,hs,fun j hj => hh _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)⟩

variable {P} {es : List E} {r : Answer ι} {s : Finset ι}

theorem tiny_gain (ho : P.Ordered es) (hp : ∀ i ∈ s, Eligible T P es i)
    (h : Load X r s) (hg : ∀ i ∈ s, bucket X r i = n) (ht : ∀ i ∈ s, TinyEnough X n i) :
    X.value s ≤ 16*(score X P (band T P hn) - P.prize none es) := by
  have he := (solve_spec T P _ _ (ε/32) (small_board T hn) (by norm_num [ε])
    (by norm_num [ε])).2 es ho _ (eighth_fractional h hg ht)
      (fun i _ hi => hp i (eighth_pos.mp hi))
  rw [eighth_value] at he
  change _ ≤ score X P (tinyTrial T P hn) at he
  unfold ε at he
  linarith only [he,(band_spec T P hn).2.1,X.value_nonneg s]

theorem lane_gain (j : ℕ) (hj : j < 200) (ho : P.Ordered es) (hp : ∀ i ∈ s, Eligible T P es i)
    (h : Load X r s) (hg : ∀ i ∈ s, bucket X r i = n) (hc : ∀ i ∈ s, InClass X n (2^j) i) :
    X.value s ≤ 16*(score X P (band T P hn) - P.prize none es) := by
  obtain ⟨u,hu,hv,f,hf⟩ := lanes (by positivity) (active_bound h hg hc)
  have he := (exactLanes_spec T P (strip hn j)).2 es ho u (by
    intro i hi
    have hh := hc i (hu hi)
    have hN : (0:ℚ) < ((2:ℕ)^j:ℕ) := by positivity
    refine ⟨hp i (hu hi),?_,?_⟩
    · rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ hN]; linarith only [hh.1]
    · rw [le_div_iff₀ hN,mul_comm]; exact hh.2) f hf
  change _ ≤ score X P (lanesTrial T P hn j) at he
  linarith only [hv,he,(band_spec T P hn).2.2 _ hj]

theorem band_gain (ho : P.Ordered es) (hp : ∀ i ∈ s, Eligible T P es i)
    (h : Load X r s) (hg : ∀ i ∈ s, bucket X r i = n)
    (ht : ∀ i ∈ s, 4*X.height i ≤ width X r i) :
    P.prize none es + X.value s/3216 ≤ score X P (band T P hn) := by
  let u := s.filter (TinyEnough X n)
  let v := s.filter (fun i => ¬ TinyEnough X n i)
  let V := score X P (band T P hn) - P.prize none es
  have us : u ⊆ s := filter_subset _ _
  have vs : v ⊆ s := filter_subset _ _
  have hu : X.value u ≤ 16*V :=
    tiny_gain T hn ho (fun i hi => hp i (us hi)) (h.restrict us)
      (fun i hi => hg i (us hi)) (fun _ hi => (mem_filter.mp hi).2)
  have hv : X.value v ≤ (200:ℕ)*(16*V) := by
    apply dyadic_lanes (n := n) 200
    · intro j hj w hw hc
      have ws := hw.trans vs
      exact lane_gain T hn j hj ho (fun i hi => hp i (ws hi))
        (h.restrict ws) (fun i hi => hg i (ws hi)) hc
    · exact fun _ hi => lt_of_not_ge (mem_filter.mp hi).2
    · intro i hi
      have hl := (Tiny.bracket (h.pos (vs hi))).2
      change width X r i < 2*Tiny.pow2 (bucket X r i) at hl
      rw [hg i (vs hi)] at hl
      unfold size
      linarith only [hl,ht i (vs hi)]
  have he : X.value u + X.value v = X.value s := sum_filter_add_sum_filter_not _ _ _
  norm_num at hv
  unfold V at hu hv
  linarith only [hu,hv,he]

end SAP.Quantitative.Path.Slots.Trial
