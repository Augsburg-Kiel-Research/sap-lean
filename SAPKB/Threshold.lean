/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.ContactTrim
public import SAPKB.Dissection

@[expose] public section

/-! The three basic comparisons at the original capacity. All parameters
are fixed independently of the input. This theorem concerns the returned
packing and its value. -/
namespace SAP.Quantitative.Cutoff
open Contact Finset

def fixed : Limits := limits (Contact.depth n)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (tag : ι ↪ Fin (Fintype.card ι))

theorem uniform_trim (k : ℕ) {s : Finset ι} {y : ι → ℝ} (hy : X.Fits s y) :
    Trimmed X k fixed s y := by
  let P := classes X k s
  have ht : 0 < σ := (Rat.cast_pos (K := ℝ)).mp (by rw [cast_σ]; exact sigma_pos)
  have hu : σ ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by rw [cast_σ,Rat.cast_one]; exact sigma_lt_one.le)
  have hr : 2*P.r < X.capacity := (third_params X k s).2.2
  obtain ⟨hl,hh⟩ := sides (P := P) hy hr ht
  have hn : 0 < n := by norm_num [n]
  exact ⟨Grid.trim (hy.restrict hl.sub) ht hu hl.tight hn,
    Grid.trim ((Lower.reflect hy).restrict hh.sub) ht hu hh.tight hn⟩

theorem geometry : Geometry X ids fixed tag :=
  geometry_of_trim X ids tag (Contact.depth n) (fun k _ _ _ hy _ => uniform_trim X k hy)

theorem scores (k : ℕ) {s : Finset ι} {y : ι → ℝ}
    (hy : X.Fits s y) (hp : 0 < X.value s) (hs : Retained X k s) :
    let m := (classes X k s).mass hp
    let cover := Covers X s (three X ids hn all fixed tag k)
    cover m.A ∧ cover m.B ∧ cover m.C :=
  three_scores X ids hn all fixed tag k hy hp hs (uniform_trim X k hy)
    (uniform_cuts X ids tag k (Contact.depth n))

theorem threshold_approx :
    X.Approx (3/2+1/2^134) (basic X ids hn all fixed tag).tasks
      (basic X ids hn all fixed tag).addr :=
  basic_approx X ids hn all fixed tag (geometry X ids tag)

end SAP.Quantitative.Cutoff
