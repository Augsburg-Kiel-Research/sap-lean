/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabMatrix

@[expose] public section

/-!
# Joining a decreasing sequence of separated scales

Use the slab from half the dyadic width to twice that width,
clipped at the roof. Intervening pieces carry only path profit.
-/
namespace SAP.Quantitative.Trim.Matrix
open Finset Tiny
variable {ι σ W : Type} [LinearOrder ι] [DecidableEq σ]

def low (n : ℤ) := pow2 n / 2
def high (roof : ℚ) (n : ℤ) := min (pow2 (n+1)) roof

def Steps (roof r : ℚ) (ns : List ℤ) :=
  ns.Pairwise (fun i j => j+2 ≤ i) ∧ r ≤ roof ∧ 0 ≤ r ∧
  ∀ n ∈ ns, pow2 n ≤ roof ∧ high roof n ≤ r

variable {roof r : ℚ} {ns : List ℤ} {i j : ℤ}

theorem low_pos (n : ℤ) : 0 < low n := half_pos (positive n)

theorem low_lt (h : pow2 i ≤ roof) : low i < high roof i := by
  rw [low,high,Tiny.succ]
  exact lt_min (by linarith only [positive i]) (by linarith only [positive i,h])

theorem separated (h : j+2 ≤ i) (roof : ℚ) : high roof j ≤ low i := by
  have he := Tiny.mono.monotone (show (j+1)+1 ≤ i by omega)
  rw [Tiny.succ (j+1)] at he
  exact (min_le_left _ _).trans (by unfold low; linarith only [he])

theorem Steps.tail (h : Steps roof r (i::ns)) : Steps roof (low i) ns := by
  obtain ⟨hl,hh⟩ := h.2.2.2 i List.mem_cons_self
  obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h.1
  refine ⟨hb,(low_lt hl).le.trans (hh.trans h.2.1),(low_pos _).le,?_⟩
  intro j hj
  exact ⟨(h.2.2.2 j (List.mem_cons_of_mem _ hj)).1,separated (ha j hj) roof⟩

variable (D : Survey σ W) (X : Instance ι) (test : Test ι σ)
    (roof : ℚ) (F : ℤ → Matrix ι σ W) (read : ℚ → σ) (g : ℤ → ℚ)

def chain : List ℤ → ℚ → Matrix ι σ W
  | [], r => gap D 0 r
  | i::ns, r =>
    let p := merge D X (chain ns (low i)) (F i)
    if high roof i < r then merge D X p (gap D (high roof i) r) else p

variable {D X test roof F read g}

theorem combine (hs : Steps roof r ns)
    (hp : ∀ i ∈ ns, Sound D X test roof (low i) (high roof i) (F i))
    (hq : ∀ i ∈ ns, Earn D X test (low i) (high roof i) (F i) read (g i)) :
    Sound D X test roof 0 r (chain D X roof F ns r) ∧
    Earn D X test 0 r (chain D X roof F ns r) read (ns.map g).sum := by
  induction ns generalizing r with
  | nil => exact ⟨sound_gap,earn_gap⟩
  | cons i ns ih =>
    obtain ⟨hp',hq'⟩ := ih hs.tail (fun _ hi => hp _ (List.mem_cons_of_mem _ hi))
      (fun _ hi => hq _ (List.mem_cons_of_mem _ hi))
    obtain ⟨hl,hr⟩ := hs.2.2.2 i List.mem_cons_self
    have hu := low_lt hl
    have hv := hu.trans_le (hr.trans hs.2.1)
    have h₁ := hp _ List.mem_cons_self
    have h₂ := hq _ List.mem_cons_self
    have hb := hp'.merge h₁ (low_pos _).le hu.le hv
    have he := Earn.merge hp' h₁ hq' h₂ (low_pos _).le hu.le hv
    rw [chain,List.map_cons,List.sum_cons,add_comm]
    split
    next ht =>
      have hn := (low_pos i).le.trans hu.le
      have hh := ht.trans_le hs.2.1
      refine ⟨hb.merge sound_gap hn hr hh,?_⟩
      simpa only [add_zero] using Earn.merge hb sound_gap he earn_gap hn hr hh
    next ht =>
      rw [← le_antisymm hr (le_of_not_gt ht)]
      exact ⟨hb,he⟩

end SAP.Quantitative.Trim.Matrix
