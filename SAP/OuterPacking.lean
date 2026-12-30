/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterLayout

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

def list {ι : Type} (X : Instance ι) (ids : List ι) (τ d : ℚ) (K q : ℕ) :=
  let Z := positions τ (ids.map X.height) (K+1)
  candidates X ids Z (largeList X d ids Z q)

variable [Fintype ι] {γ : ℚ} {q K k b d cap : ℕ}

theorem Chosen.recover (h : Chosen P y l u far col) (g : Geometry P y)
    (hd : 0 < P.d) (hq : P.X.capacity ≤ q*P.d)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hl : Narrow P.X P.s y P.r P.τ l) (hu : Narrow P.X P.s (reflect P.X y) P.r P.τ u)
    (tl : Trim P.X l y P.τ γ K) (tu : Trim P.X u (reflect P.X y) P.τ γ K)
    (ids : List ι) (all : ∀ i, i ∈ ids) (tag : ι ↪ Fin (Fintype.card ι))
    (dis : Dissections k b d (γ/4))
    (hc : 1+((d+1)*b)*(rate P.X.capacity P.d P.τ + limit) ≤ cap) :
    (1-γ)^2 * (P.X.value (large P) + P.X.value l + P.X.value u) ≤
      P.X.value (solve (list P.X ids P.τ P.d K q) tag far k b d cap).tasks := by
  obtain ⟨l',ls,bl,lv⟩ := tl.restrict hl
  obtain ⟨u',us,bu,uv⟩ := tu.restrict hu
  have hd' : P.r < P.d := by linarith only [g.gap,hd]
  obtain ⟨hb,big,_⟩ := large_spec (P := P) g.large
  obtain ⟨a,ha,lo,up,guard,_⟩ := together_guard 1 g.fits g.room hd' hd hq g.pos ids all
    hb big bl bu
  obtain ⟨t,D,eq⟩ := draw g (h.restrict ls us) all ha lo up guard
  have cert := D.recover tag hd hg dis hc
  rw [eq] at cert
  rw [sq,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hg')) cert
  have du : Disjoint (large P ∪ l') u' := by
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hi with a|a
    · exact (hd'.trans_le (big i a)).not_ge (bu.height (Lower.reflect g.fits) hj)
    · have h' := bu.near i hj
      unfold reflect at h'
      have cap : 2*(P.r:ℝ) < P.X.capacity := by exact_mod_cast g.room
      have low : y i + P.X.height i ≤ P.r := bl.near i a
      change (P.X.capacity:ℝ)-y i-P.X.height i+P.X.height i ≤ P.r at h'
      linarith only [cap,h',low,P.X.height_pos i]
  have dl : Disjoint (large P) l' :=
    disjoint_left.mpr fun i hi hj => (hd'.trans_le (big i hi)).not_ge (bl.height g.fits hj)
  have he : P.X.value a.tasks = P.X.value (large P)+P.X.value l'+P.X.value u' := by
    rw [ha.tasks,Instance.value,sum_union du,sum_union dl]
    rfl
  change (1-γ)*P.X.value l ≤ P.X.value l' at lv
  change (1-γ)*P.X.value u ≤ P.X.value u' at uv
  rw [he]
  change (1-γ)*(P.X.value (large P)+P.X.value l+P.X.value u) ≤ _
  linarith only [lv,uv,mul_nonneg hg (P.X.value_nonneg (large P))]

end SAP.Outer
