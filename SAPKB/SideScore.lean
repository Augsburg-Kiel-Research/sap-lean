/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.SideRecover
public import SAPKB.Threshold

@[expose] public section

/-! No change in the program, parameters or finite lists is needed to
add one-sided witnesses to comparison C. -/
namespace SAP.Quantitative.Cutoff
open Contact Contact.Drawing Finset Dissection
variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι) (k : ℕ)
    (ids : List ι) (tag : ι ↪ Fin (Fintype.card ι)) {s l u : Finset ι} {y : ι → ℝ}

theorem one_edge_given (g : Limits) (cuts : Cuts X k ids g tag) (all : ∀ i, i ∈ ids) (hy : X.Fits s y)
    (h : Witnesses (classes X k s) l u)
    (hl : Narrow X s y (classes X k s).r σ l)
    (hu : Narrow X s (reflect X y) (classes X k s).r σ u)
    (tl : Trim X l y σ e g.depth) (tu : Trim X u (reflect X y) σ e g.depth) :
    (1-e)^2 * (X.value (large (classes X k s)) + X.value l + X.value u) ≤
      X.value (thirdAnswer X k ids g tag).tasks := by
  have ht : 0 < σ := (Rat.cast_pos (K := ℝ)).mp (by rw [cast_σ]; exact sigma_pos)
  have ht' : σ ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by rw [cast_σ,Rat.cast_one]; exact sigma_lt_one.le)
  obtain ⟨hr,hm,hr'⟩ := third_params X k s
  have eg : 0 ≤ e := by norm_num [e,n]
  have eg' : e ≤ 1 := by norm_num [e,n]
  exact Witnesses.recover (P := ⟨X,s,limitHeight X k,σ*(band k*X.capacity),σ⟩) (γ := e) (K := g.depth) (q := q X k) (B := g.sides) (tag := tag) (M := table X k ids g tag)
    (root := frame (places X k ids g)) h hy ht ht' hr hm hr' (trial k X.cap_pos).1.medium
    (trial k X.cap_pos).1.count eg eg' hl hu tl tu ids all
    (width_eq X k g).symm.le rfl (fun p hp => List.mem_toFinset.mpr hp) cuts

theorem one_edge (all : ∀ i, i ∈ ids) (hy : X.Fits s y)
    (h : Witnesses (classes X k s) l u)
    (hl : Narrow X s y (classes X k s).r σ l)
    (hu : Narrow X s (reflect X y) (classes X k s).r σ u) :
    (1-e)^2 * (X.value (large (classes X k s)) + X.value l + X.value u) ≤
      X.value (thirdAnswer X k ids fixed tag).tasks := by
  have ht : 0 < σ := (Rat.cast_pos (K := ℝ)).mp (by rw [cast_σ]; exact sigma_pos)
  have ht' : σ ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by rw [cast_σ,Rat.cast_one]; exact sigma_lt_one.le)
  have hn : 0 < n := by norm_num [n]
  exact one_edge_given X k ids tag fixed (uniform_cuts X ids tag k (Contact.depth n))
    all hy h hl hu (Grid.trim (hy.restrict hl.sub) ht ht' hl.tight hn)
    (Grid.trim ((Lower.reflect hy).restrict hu.sub) ht ht' hu.tight hn)

end SAP.Quantitative.Cutoff
