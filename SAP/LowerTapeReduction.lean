/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapePromise

@[expose] public section

/-! # A polynomial-time reduction from explicit bipartite Unique Games to SAP -/

namespace SAP.Lower.Tape
open Game Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def query (ξ : ℚ) (d : Data) : Query := (output d,(b+f+2*ξ)*d.1*profitScale)

theorem query_time (ξ : ℚ) : ComputableInPolyTime (query ξ) dataCode queryCode :=
  output_time.prod (rat_mul' (rat_mul' (const (b+f+2*ξ)) (cast_time (fst _ _))) (const (profitScale : ℚ)))

theorem compile_promises {n m k : ℕ} {ρ ξ : ℚ} (hs : Separates ρ ξ)
    {T : Tests n m} {qs : TestsList} (A : Layout T (columns qs))
    (hl : qs.length = m) (hn : 0 < n)
    (h : Replication (7*k*n) ((7*k*n)*(7*k*n)^2) ((7*k*n)^2) (2*k*n) ξ) :
    (T.Yes ξ → Yes ρ (query ξ (compile k qs))) ∧
    (T.FullNo ξ → No (query ξ (compile k qs))) := by
  let B := A.pad (7*k)
  let G := B.make h
  have he : compile k qs =
      ((7*k*n)*(7*k*n)^2,7*k*m*(7*k*n)^2,2*k*n,(7*k*n)^2,
        (ordered ((7*k*n)^2) (padRows (7*k) m (columns qs))).map Prod.snd) := by
    unfold compile
    rw [hl,← T.size]
  rw [he]
  obtain ⟨hy,hu⟩ := B.limits h hs.1.le
  constructor
  · intro ht
    obtain ⟨z,hz,hv⟩ := hy (T.pad_yes _ ht)
    refine ⟨_,inferInstance,G.scaled,G.restricted,B.rows h,z,hz,?_⟩
    refine lt_of_lt_of_le ?_ hv
    have hh := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hs.2.2 h.total_pos)
      (show (0 : ℚ) < profitScale by norm_num [profitScale])
    simpa only [query,mul_assoc] using hh
  · intro ht
    exact ⟨_,inferInstance,G.scaled,G.restricted,B.rows h,hu (T.pad_no _ (ht.uniform hn _))⟩

variable {l : ℕ}

def reduce (s k : ℕ) (ξ : ℚ) (g : Source l) := query ξ (compile k (sample s g))

theorem reduce_time (s k l : ℕ) (ξ : ℚ) :
    ComputableInPolyTime (reduce s k ξ) (sourceCode l) queryCode :=
  (query_time ξ).comp ((compile_time k).comp (sample_time l s))

def High (α : ℚ) (g : Source l) : Prop :=
  ∃ (e u v : ℕ) (G : Table e u v l), 0 < e ∧ describe G = g ∧ G.High α

def Low (β : ℝ) (g : Source l) : Prop :=
  ∃ (e u v : ℕ) (G : Table e u v l), 0 < e ∧ describe G = g ∧ G.Low β

theorem reduction {ρ ξ : ℚ} (hs : Separates ρ ξ) :
    ∃ (s k : ℕ) (α : ℚ) (β : ℝ), 0 < α ∧ 0 < β ∧
      ∀ l : ℕ, 0 < l → ComputableInPolyTime (reduce s k ξ) (sourceCode l) queryCode ∧
        ∀ g : Source l, (High α g → Yes ρ (reduce s k ξ g)) ∧ (Low β g → No (reduce s k ξ g)) := by
  obtain ⟨s,α,β,hp,ha,hb,hT⟩ := list_promises hs.1 hs.2.1
  obtain ⟨k,hk⟩ := Tests.padding_parameter hs.1
  refine ⟨s,k,α,β,ha,hb,?_⟩
  intro l hl
  let : NeZero l := ⟨hl.ne'⟩
  let : NeZero s := ⟨hp.ne'⟩
  have step {e u v : ℕ} (G : Table e u v l) (he : 0 < e) :
      (G.High α → Yes ρ (reduce s k ξ (describe G))) ∧
      (G.Low β → No (reduce s k ξ (describe G))) := by
    let : NeZero e := ⟨he.ne'⟩
    have hn := G.questions_pos s
    let c := sample_spec G s
    let A := Layout.enumeration (G.question e s) encodePoint encodePoint_inj c
    obtain ⟨hy,hu⟩ := compile_promises hs A c.length hn (hk _ hn)
    obtain ⟨hy',hu'⟩ := hT G e G.table_degree
    exact ⟨hy ∘ hy',hu ∘ hu'⟩
  refine ⟨reduce_time s k l ξ,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨_,_,_,G,he,rfl,hg⟩
    exact (step G he).1 hg
  · rintro ⟨_,_,_,G,he,rfl,hg⟩
    exact (step G he).2 hg

end SAP.Lower.Tape
