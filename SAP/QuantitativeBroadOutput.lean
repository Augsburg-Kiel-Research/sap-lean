/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadComparison

@[expose] public section

/-!
# Reading a solution of a projected dissection

The chosen route stays feasible when the algorithm drops rejected
reservations. The interval property justifies every placement inside
the surviving reservations, including its endpoint at the band edge.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset SAP.Quantitative.Trim.Matrix Tiny
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι]
  (D : Survey σ W) (X : Instance ι) (test : Test ι σ) (roof : ℚ) (n : ℤ)
  (V : Finset ℚ) (b : σ) (v : ℚ) (j : ι)

def grid : Grid :=
  let Z := V.sort (· ≤ ·)
  ⟨(Z ×ˢ Z).map (fun p => Cell.choose (max (low n) p.1) p.2),low n,high roof n⟩

def attempt : Trial ι σ W :=
  ⟨project D (low n) (high roof n),X,check test roof (low n) (high roof n) b,v,j⟩

def output (e : Entry ι W) : Piece ι W := ⟨e.x,e.S.collect X⟩

variable {D X test roof n V b v j} {a : σ} {e : Entry ι W} {L R : ι → ℚ}

omit [LinearOrder ι] [Fintype ι] in
theorem listed {i : ι} (hi : L i ∈ V ∧ R i ∈ V) :
    locate n L R i ∈ (grid roof n V).cells :=
  List.mem_map.mpr ⟨(L i,R i),List.mem_product.mpr
    ⟨(mem_sort _).mpr hi.1,(mem_sort _).mpr hi.2⟩,rfl⟩

omit [Fintype ι] in
theorem booked_collect {l r : ℚ} {S : Stock ι} {x : W}
    (h : Booked D X test v l r a b x S) :
    Packed X S.L S.R (S.collect X) ∧ (S.collect X).tasks ⊆ S.jobs := by
  obtain ⟨hh,hg,_⟩ := greedy_spec (fun i hi => (h i hi).fit)
  exact ⟨hh,hg⟩

variable [DecidableEq σ]

theorem valid (h : pow2 n ≤ roof)
    (he : ((a,b),e) ∈ (attempt D X test roof n b v j).run (grid roof n V)) :
    Band D X test roof (low n) (high roof n) a b (output X e) := by
  let G := grid roof n V
  have hl : G.l ≤ low n := G.left G.low_mem
  have hr : high roof n ≤ G.r := G.right G.high_mem
  have hv := Trial.safe_run _ _ _ he
  have hp : D.Path (low n) (high roof n) a b e.x :=
    (projected hl hr (low_lt h).le).mp hv.path
  have hb (hg : Regular D test (low n) (high roof n) a b) :
      Booked (project D (low n) (high roof n)) X
        (check test roof (low n) (high roof n) b) v G.l G.r a b e.x e.S :=
    hv.tickets (regular hg hl hr (low_lt h).le)
  refine ⟨hp,?_,?_⟩
  · intro hg
    obtain ⟨hs,hu⟩ := booked_collect (hb hg)
    have reads (i : ι) (hi : i ∈ (e.S.collect X).tasks) (z : ℚ)
        (hl : e.S.L i ≤ z) (hr : z ≤ e.S.R i) :
        low n ≤ z ∧ z ≤ high roof n ∧ D.passes test a b e.x i z := by
      have hh := hb hg i (hu hi)
      have h₁ := (pass _).mp hh.start
      have h₂ := (pass _).mp hh.stop
      exact ⟨h₁.1.trans hl,hr.trans h₂.2.1,hg _ hp i _ _ _ h₁.1 hl hr h₂.2.1
        h₁.2.2.1 h₂.2.2.1⟩
    have readL (i : ι) (hi : i ∈ (e.S.collect X).tasks) :=
      reads i hi _ (hs.range i hi).1
        ((le_add_of_nonneg_right (X.pos i).le).trans (hs.range i hi).2)
    have readR (i : ι) (hi : i ∈ (e.S.collect X).tasks) :=
      reads i hi _ ((hs.range i hi).1.trans (le_add_of_nonneg_right (X.pos i).le))
        (hs.range i hi).2
    exact ⟨hp,fun i hi => ⟨(readL i hi).1,(readR i hi).2.1⟩,
      fun i hi => (readL i hi).2.2,fun i hi => (readR i hi).2.2,hs.apart⟩
  · intro hg ht i hi
    have hh := hb hg _ ((booked_collect (hb hg)).2 hi)
    exact ((pass _).mp hh.start).2.2.2 ht

theorem profit {x : W} {s : Finset ι}
    (h : pow2 n ≤ roof) (hg : Regular D test (low n) (high roof n) a b)
    (he : ((a,b),e) ∈ (attempt D X test roof n b v j).run (grid roof n V))
    (hv : 0 ≤ v) (hj : j ∈ s) (hk : s.sum (coupon X j) ≤ e.k)
    (hp : D.pay x ≤ D.pay e.x) :
    D.pay x + v*s.sum X.height/36 ≤ D.score X (output X e) := by
  let G := grid roof n V
  have hl : G.l ≤ low n := G.left G.low_mem
  have hr : high roof n ≤ G.r := G.right G.high_mem
  have hall := Trial.safe_run _ _ _ he
  have ht := regular (roof := roof) hg hl hr (low_lt h).le
  have hh := hall.tickets ht
  have hu : v*(e.k*mesh X j) ≤ 4*X.value (e.S.collect X).tasks :=
    (hall.funds ht).profit (fun i hi => (hh _ hi).fit) hv (fun i hi => (hh _ hi).price)
  have he' := (coupon_total X s j hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mesh_pos X j).le) (by norm_num))
  change _ ≤ D.pay e.x + X.value (e.S.collect X).tasks
  linarith only [hu,hp,mul_le_mul_of_nonneg_left he' hv]

end SAP.Quantitative.Trim.Broad
