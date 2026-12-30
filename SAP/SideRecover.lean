/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.SideLayout

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι} {l u : Finset ι}
    {y : ι → ℝ} {M : Menu (Place P.X)} {root : Disk (Place P.X)}
    {tag : ι ↪ Fin (Fintype.card ι)} {γ : ℚ} {q K B : ℕ}

theorem Witnesses.recover (h : Witnesses P l u)
    (hy : P.X.Fits P.s y) (ht : 0 < P.τ) (ht' : P.τ ≤ 1)
    (hr : 2*P.r < P.d) (hm : P.d + P.r ≤ P.X.capacity) (hr' : 2*P.r < P.X.capacity)
    (hd : 0 < P.d) (hq : P.X.capacity ≤ q*P.d)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hl : Narrow P.X P.s y P.r P.τ l) (hu : Narrow P.X P.s (reflect P.X y) P.r P.τ u)
    (tl : Trim P.X l y P.τ γ K) (tu : Trim P.X u (reflect P.X y) P.τ γ K)
    (ids : List ι) (all : ∀ i, i ∈ ids)
    (hc : 1 + B * rate P.X.capacity P.d P.τ ≤ M.cap)
    (lists : M.ids = candidates P.X ids (positions P.τ (ids.map P.X.height) K)
      (largeList P.X P.d ids (positions P.τ (ids.map P.X.height) K) q))
    (frame : ∀ p ∈ M.ids, p ∈ root.inside)
    (cuts : Partitionable (candidates P.X ids (positions P.τ (ids.map P.X.height) K)
      (largeList P.X P.d ids (positions P.τ (ids.map P.X.height) K) q)) tag M root B (γ/4)) :
    (1-γ)^2 * (P.X.value (large P) + P.X.value l + P.X.value u) ≤
      P.X.value (M.solve (data P.X) root).tasks := by
  obtain ⟨l',ls,bl,lv⟩ := tl.restrict hl
  obtain ⟨u',us,bu,uv⟩ := tu.restrict hu
  have hd' : P.r < P.d := by linarith only [hr,hd]
  obtain ⟨hb,big,_⟩ := large_spec (P := P) hm
  obtain ⟨a,ha,lo,up⟩ := together_tight hy hr' hd' hd hq ht ids all
    hb big bl bu
  obtain ⟨t,D,eq⟩ := (h.restrict ls us).layout ht ht' hr hr' hm all ha lo up
  have cert := D.recover hd hg hc lists frame cuts
  rw [eq] at cert
  rw [sq,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hg')) cert
  have du : Disjoint (large P ∪ l') u' := by
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hi with a|a
    · exact (mem_filter.mp (h.upper (us hj))).2 (big i a)
    · have h' := bu.near i hj
      unfold reflect at h'
      have cap : 2*(P.r:ℝ) < P.X.capacity := by exact_mod_cast hr'
      have low : y i + P.X.height i ≤ P.r := bl.near i a
      change (P.X.capacity:ℝ)-y i-P.X.height i+P.X.height i ≤ P.r at h'
      linarith only [cap,h',low,P.X.height_pos i]
  have dl : Disjoint (large P) l' :=
    disjoint_left.mpr fun i hi hj => (mem_filter.mp (h.lower (ls hj))).2 (big i hi)
  have he : P.X.value a.tasks = P.X.value (large P)+P.X.value l'+P.X.value u' := by
    rw [ha.tasks,Instance.value,sum_union du,sum_union dl]
    rfl
  change (1-γ)*P.X.value l ≤ P.X.value l' at lv
  change (1-γ)*P.X.value u ≤ P.X.value u' at uv
  rw [he]
  change (1-γ)*(P.X.value (large P)+P.X.value l+P.X.value u) ≤ _
  linarith only [lv,uv,mul_nonneg hg (P.X.value_nonneg (large P))]

end SAP.Contact.Drawing
