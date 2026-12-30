/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxCompute
public import DSA.LocalPacking

@[expose] public section

/-!
# Executable small-request placement

The list algorithm computes rational addresses, including the final
coloring of the common-height boxes. Sorting the input labels gives the
finite-set interface for local reconstruction in the sweep.
-/

namespace DSA.Box.Algorithm
open Finset

variable {ι : Type} {X : Instance ι} {u a H C : ℚ} {xs : List ι} {v : Trays ι}

section ListPacking
variable [DecidableEq ι]

theorem place (h : Good X u xs v) (hu : 0 < u) (hh : 0 ≤ H)
    (hp : ∀ t, charge X u v.groups t ≤ H) :
    Inside X H xs (splice X u v.groups v.offset) := by
  by_cases hn : v.groups = []
  · have hx : xs = [] := by simpa [hn] using h.perm.symm
    rw [hx]
    constructor <;> simp
  let k := ⌊H / u⌋₊
  have hk (t : ℚ) : (here (onHulls X) v.groups.toFinset t).card ≤ k := by
    have he : here (onHulls X) v.groups.toFinset t = (v.groups.filter (hull X t)).toFinset := by
      ext l
      simp only [here,mem_filter,List.mem_toFinset,List.mem_filter]
      exact and_congr_right (fun hl => onHulls_active X (h.nonempty l hl) t)
    rw [he]
    apply (List.toFinset_card_le _).trans
    apply Nat.le_floor
    exact (le_div_iff₀' hu).mpr (hp t)
  have hc := color_spec ∅ hk
  have room : Room (onHulls X) k v.groups :=
    ⟨hn,color (onHulls X) ∅ v.groups,
      fun i hi => by simpa using hc.bound i (List.mem_toFinset.mpr hi),
      fun i hi j hj => hc.sep i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj)⟩
  have hy := splice_spec hu h.nonempty h.inside room
  have hku : k*u ≤ H := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hh hu.le))
  exact ⟨fun i hi => hy.bottom i (h.perm.mem_iff.mpr hi),
    fun i hi => (hy.top i (h.perm.mem_iff.mpr hi)).trans hku,
    fun i hi j hj => hy.sep i (h.perm.mem_iff.mpr hi) j (h.perm.mem_iff.mpr hj)⟩

def pack (X : Instance ι) (a C : ℚ) (xs : List ι) :=
  let v := pointwise X (order a) (rho a*C) xs
  splice X (block (order a) (rho a*C)) v.groups v.offset

theorem pack_spec (ha : 0 < a) (h1 : a ≤ 1) (hC : 0 ≤ C)
    (hl : ∀ t, amount X xs t ≤ C) (hx : ∀ i ∈ xs, X.height i ≤ rho a * C) :
    Inside X ((1+a)*C) xs (pack X a C xs) := by
  by_cases he : xs = []
  · rw [he]
    constructor <;> simp
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs he
  have hh := (X.pos i).trans_le (hx i hi)
  have hp : 8 ≤ order a := (show 8 ≤ 32 by omega).trans (order_ge ha h1)
  have hp0 : 0 < order a := by omega
  obtain ⟨hg,hload⟩ := pointwise_spec hp hh hx
  apply place hg (by unfold block; positivity) (by positivity)
  intro t
  exact (hload t).trans ((add_le_add_left (mul_le_mul_of_nonneg_left (hl t)
    (by positivity : 0 ≤ 1 + 10 / (order a : ℚ))) _).trans (power_bound ha h1 hC))

end ListPacking

variable [LinearOrder ι] [Fintype ι]

def smallPack (X : Instance ι) (a : ℚ) (s : Finset ι) (C : ℚ) : ι → ℚ :=
  pack X a C s.sort

theorem smallPack_spec (X : Instance ι) (ha : 0 < a) (h1 : a ≤ 1) :
    Sweep.SmallPack X a (rho a) (smallPack X a) := by
  intro s C hC hl hx
  have ha' (t : ℚ) : amount X s.sort t ≤ C := by
    have he : amount X s.sort t = amount X s.toList t :=
      ((s.sort_perm_toList (· ≤ ·)).map _).sum_eq
    rw [he,amount_finset]
    exact hl t
  have hy := pack_spec ha h1 hC ha' (fun i hi => hx i (mem_sort _ |>.mp hi))
  exact ⟨fun i hi => ⟨hy.bottom i ((mem_sort _).mpr hi), hy.top i ((mem_sort _).mpr hi)⟩,
    fun i hi j hj => hy.sep i ((mem_sort _).mpr hi) j ((mem_sort _).mpr hj)⟩

theorem smallPack_fits (X : Instance ι) (ha : 0 < a) (h1 : a ≤ 1)
    (hC : X.peak ≤ C) (hx : ∀ i, X.height i ≤ rho a * C) :
    X.Fits (fun i => (smallPack X a univ C i : ℝ)) (↑((1+a)*C : ℚ)) := by
  have hn := X.peak_nonneg.trans hC
  obtain ⟨hw,hs⟩ := smallPack_spec X ha h1 univ C hn
    (fun t => by simpa [Instance.load] using (X.load_le_peak t).trans hC)
    (fun i _ => hx i)
  exact ⟨by exact_mod_cast (show (0:ℚ) ≤ (1+a)*C by positivity),
    fun i => by exact_mod_cast (hw i (mem_univ i)).1,
    fun i => by exact_mod_cast (hw i (mem_univ i)).2,
    fun i j hne hm => by exact_mod_cast hs i (mem_univ i) j (mem_univ j) hne hm⟩

end DSA.Box.Algorithm
