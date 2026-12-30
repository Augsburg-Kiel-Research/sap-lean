/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadOutput

@[expose] public section

/-!
# A reference path pays for its eligible tasks

In the projected graph the accepted interval is precisely the
clipped window. Strict containment in the chosen cell gives both
negative endpoint tests.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset SAP.Quantitative.Trim.Matrix Tiny
variable {ι σ W : Type} {D : Survey σ W} {X : Instance ι}
    {test : Test ι σ} {roof : ℚ} {n : ℤ} {V : Finset ℚ} {a b : σ} {x : W}
    {L R : ι → ℚ} {s : Finset ι} {y : ι → ℝ} {i j : ι} {v : ℚ}

theorem reads (h : Comparison D X test roof n a b x L R s y)
    (hi : i ∈ s) (z : ℚ) :
    (project D (low n) (high roof n)).passes
      (check test roof (low n) (high roof n) b) a b x i z ↔
      max (low n) (L i) ≤ z ∧ z ≤ R i := by
  rw [pass]
  obtain ⟨_,hr,hu⟩ := h.reaches _ hi
  constructor
  · rintro ⟨hl,hh,ht,_⟩
    obtain ⟨ha,hb⟩ := (h.offers i hi z hl hh).mp ht
    exact ⟨max_le hl ha,hb⟩
  rintro ⟨hl,hh⟩
  obtain ⟨hl,ha⟩ := max_le_iff.mp hl
  have hh' : z ≤ high roof n := hh.trans (le_min hr.le hu)
  refine ⟨hl,hh',(h.offers _ hi _ hl hh').mpr ⟨ha,hh⟩,?_⟩
  intro ht ht'
  have hg : D.passes test a b x i (high roof n) := by
    rw [Survey.passes,(D.last h.path).2]
    exact ht'
  have he := ((h.offers _ hi _ (low_lt h.room).le le_rfl).mp hg).2
  have ht₁ := (min_lt_iff.mp ht).resolve_right (lt_irrefl roof)
  rw [high,min_eq_left ht₁.le] at he
  exact hr.not_ge he

variable [Fintype ι]

theorem accepted (h : Comparison D X test roof n a b x L R s y)
    (hw : Wide X s n L R) (hi : i ∈ s) (hp : v * X.height i ≤ X.profit i) :
    let T := attempt D X test roof n b v j
    i ∈ (T.locals (T.D.atHeight a b x) (locate n L R i)).jobs := by
  let Q := locate n L R i
  obtain ⟨hl,ha,hh,hr⟩ := hw.cell hi
  exact mem_filter.mpr ⟨mem_univ _,hp,hw.fit hi,
    (reads h hi Q.s).mpr ⟨ha,Q.st.le.trans hh⟩,
    (reads h hi Q.t).mpr ⟨ha.trans Q.st.le,hh⟩,
    fun he => hl.not_ge ((reads h hi Q.l).mp he).1,
    fun he => hr.not_ge ((reads h hi Q.r).mp he).2⟩

variable [LinearOrder ι] [DecidableEq σ]

theorem reference (h : Comparison D X test roof n a b x L R s y)
    (hw : Wide X s n L R) (hm : ∀ i ∈ s, L i ∈ V ∧ R i ∈ V)
    (hc : ∃ m c, ∀ i ∈ s, m ≤ (locate n L R i).n ∧ Cell.color m (locate n L R i) = c)
    (hj : j ∈ s) (ht : ∀ i ∈ s, X.height i ≤ X.height j) (hv : 0 ≤ v)
    (hp : ∀ i ∈ s, v * X.height i ≤ X.profit i) :
    ∃ e, ((a,b),e) ∈ (attempt D X test roof n b v j).run (grid roof n V) ∧
      D.pay x + v*s.sum X.height/36 ≤ D.score X (output X e) := by
  let G := grid roof n V
  let T := attempt D X test roof n b v j
  have hs : T.Claim G (T.D.atHeight a b x) (locate n L R) s :=
    ⟨fun _ hi => listed (hm _ hi),hc,coupon_budget X s j ht,
      fun Q _ hu hq => hw.capacity h hu hq,fun i hi => accepted h hw hi (hp i hi)⟩
  have hl : G.l ≤ low n := G.left G.low_mem
  have hr : high roof n ≤ G.r := G.right G.high_mem
  have hx : T.D.Path G.l G.r a b x := (projected hl hr (low_lt h.room).le).mpr h.path
  obtain ⟨e,he,hk,hg⟩ := hs.run a b x hx h.short (fun _ _ _ => rfl)
  exact ⟨e,he,profit h.room h.regular he hv hj hk hg⟩

end SAP.Quantitative.Trim.Broad
