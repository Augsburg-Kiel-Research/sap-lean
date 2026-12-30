/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeHardness

@[expose] public section

/-! # From an approximation algorithm to polynomial decision procedures -/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- A lower estimate of the optimum with approximation factor `ρ` on
the restricted integer instances. Any feasible approximate solution gives
such an estimate by summing the profits of its selected tasks. -/
def ApproxValue (ρ : ℝ) (alg : Output → ℚ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (X : SAP.Instance ι) (o : Output),
    Restricted X → Presents X o →
      (∃ z, X.Feasible z ∧ alg o ≤ X.value z) ∧
        ∀ s, X.Feasible s → (X.value s : ℝ) ≤ ρ*alg o

def classify (alg : Output → ℚ) (q : Query) := decide (q.2 < alg q.1)

theorem classify_time {alg : Output → ℚ} (ha : ComputableInPolyTime alg outputCode encRat) :
    ComputableInPolyTime (classify alg) queryCode encBool :=
  rat_lt' (snd _ _) (ha.comp (fst _ _))

theorem distinguishes {ρ : ℝ} (hρ : 1 ≤ ρ) {alg : Output → ℚ} (ha : ApproxValue ρ alg)
    (q : Query) : (RealYes ρ q → classify alg q = true) ∧ (No q → classify alg q = false) := by
  constructor
  · rintro ⟨ι,fi,X,hx,hp,z,hz,hv⟩
    have hu := (ha ι X q.1 hx hp).2 z hz
    exact decide_eq_true (Rat.cast_lt.mp
      (lt_of_mul_lt_mul_left (hv.trans_le hu) (zero_le_one.trans hρ)))
  · rintro ⟨ι,fi,X,hx,hp,hu⟩
    obtain ⟨z,hz,hv⟩ := (ha ι X q.1 hx hp).1
    exact decide_eq_false (not_lt.mpr (hv.trans (hu z hz)))

/-- Every language with a polynomial-time verifier and polynomially long
certificates has a polynomial-time decision procedure. -/
def NPInP : Prop :=
  ∀ (α : Type) (E : α ↪ List Bool) (A : Set α), InNP E A →
    ∃ d : α → Bool, ComputableInPolyTime d E encBool ∧ ∀ x, d x = true ↔ x ∈ A

theorem collapse (ug : UniqueGames) {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819)
    {alg : Output → ℚ} (ha : ApproxValue ρ alg)
    (ht : ComputableInPolyTime alg outputCode encRat) : NPInP := by
  intro α E A hA
  obtain ⟨r,hr,hy,hn⟩ := hard ug hρ hu α E A hA
  refine ⟨classify alg ∘ r,(classify_time ht).comp hr,?_⟩
  intro x
  have hh := distinguishes hρ ha (r x)
  exact ⟨fun h => by
    by_contra he
    exact Bool.false_ne_true ((hh.2 (hn x he)).symm.trans h),fun h => hh.1 (hy x h)⟩

/-- One output bit per task in input order. Even the coordinates may be
omitted, as long as the chosen tasks admit some real-address packing. -/
def ApproxMask (ρ : ℝ) (alg : Output → List Bool) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : SAP.Instance ι) (js : List ι),
    Restricted X → js.Nodup → (∀ i, i ∈ js) →
      ∃ z, alg (X.capacity,js.map (fields X)) = js.map (fun i => decide (i ∈ z)) ∧
        X.Feasible z ∧ ∀ s, X.Feasible s → (X.value s : ℝ) ≤ ρ*X.value z

def contribution (z : Row × Bool) : ℚ := if z.2 then z.1.2.2.2 else 0
def profit (alg : Output → List Bool) (o : Output) : ℚ :=
  ((o.2.zip (alg o)).map contribution).sum

theorem profit_time {alg : Output → List Bool}
    (ht : ComputableInPolyTime alg outputCode (encList encBool)) :
    ComputableInPolyTime (profit alg) outputCode encRat := by
  have hc : ComputableInPolyTime contribution (encProd rowCode encBool) encRat := by
    unfold contribution rowCode
    fun_prop
  exact rat_sum.comp ((ComputableInPolyTime.map hc).comp
    ((zip rowCode encBool).comp ((snd encRat (encList rowCode)).prod ht)))

theorem ApproxMask.value {ρ : ℝ} {alg : Output → List Bool} (ha : ApproxMask ρ alg) :
    ApproxValue ρ (profit alg) := by
  classical
  intro ι fi X o hx hp
  obtain ⟨hc,js,hn,hj,he⟩ := hp
  obtain ⟨z,hz,hs,hu⟩ := ha ι X js hx hn hj
  have hv : profit alg o = X.value z := by
    have ho : o = (X.capacity,js.map (fields X)) := Prod.ext hc he
    have hf : (js.toFinset.filter (fun i => i ∈ z)) = z := by ext; simp [hj]
    unfold profit
    rw [ho,hz]
    dsimp only
    rw [List.zip_map',List.map_map,←List.sum_toFinset _ hn]
    unfold SAP.Instance.value
    conv_rhs => rw [←hf,Finset.sum_filter]
    simp [contribution,fields,Function.comp_def]
  exact ⟨⟨z,hs,hv.le⟩,fun s h => by rw [hv];exact hu s h⟩

theorem mask_collapse (ug : UniqueGames) {ρ : ℝ} (hρ : 1 ≤ ρ) (hu : ρ < 1107412/1100819)
    {alg : Output → List Bool} (ha : ApproxMask ρ alg)
    (ht : ComputableInPolyTime alg outputCode (encList encBool)) : NPInP :=
  collapse ug hρ hu ha.value (profit_time ht)

end SAP.Lower.Tape
