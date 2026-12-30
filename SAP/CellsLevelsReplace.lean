/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsLevelsEntry
public import SAP.CellsLevelsCompare

@[expose] public section

/-!
# Replacing maximal higher runs

Split at the first ordinary slot. The preceding run is replaced by one
entry of the previous table. Endpoint stability preserves the cell
permissions and both witness tests throughout the replacement.
-/
namespace SAP.Cells.Levels

variable {ι σ E : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (P : Sweep ι σ E m) (p : ℤ → ι → ℚ) (L : Level T E) (ls : List (Level T E))
    (as : List (Entry ι σ E)) (η : ℚ)

theorem split (es : List E) (hr : Ranks (L::ls) es) :
    Ranks ls es ∨ ∃ xs e ys, es = xs++e::ys ∧ Ranks ls xs ∧ L.keep e ∧ Ranks (L::ls) ys := by
  induction es with
  | nil => exact Or.inl (by simp [Ranks])
  | cons a es ih =>
    have ht : Ranks (L::ls) es := fun _ h => hr _ (List.mem_cons_of_mem _ h)
    by_cases ha : L.keep a
    · exact Or.inr ⟨[],a,es,rfl,by simp [Ranks],ha,ht⟩
    obtain ⟨l,hl,hk⟩ := hr _ List.mem_cons_self
    have hh := (List.mem_cons.mp hl).resolve_left (fun h => ha (h ▸ hk))
    have push (xs : List E) (h : Ranks ls xs) : Ranks ls (a::xs) := by
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨l,hh,hk⟩
      · exact h _ he
    rcases ih ht with h|⟨xs,e,ys,rfl,h,hk,ht'⟩
    · exact Or.inl (push es h)
    · exact Or.inr ⟨a::xs,e,ys,rfl,push _ h,hk,ht'⟩

variable [Fintype ι]

def score (es : List E) := P.pay es + (1-11*η)*gain p ls (es.map P.time)

structure Table : Prop where
  valid : ∀ a ∈ as, Sound P ls a
  best : ∀ (s : σ) (es : List E), es ≠ [] → P.walk s es →
    es.map P.time <:+: List.finRange m → Ranks ls es →
    ∀ p : ℤ → ι → ℚ, Against P p η es ls →
    ∃ j : Fin as.length, Matches P s (P.finish s es) (es.map P.time) (as.get j) ∧
      score P p ls η es ≤ P.pay (as.get j).steps + X.value (as.get j).body.tasks

variable [DecidableEq σ]

abbrev Chain (v t u : σ) (es : List E) (js : List (Fin as.length)) :=
  Chains.Decomp (L.program P v t) L.keep (rows X as) u es js

def paid (es : List E) (js : List (Fin as.length)) :=
  P.pay es + Chains.credit (rows X as) js

variable {P p L ls as η}

theorem prepend (ha : Table P ls as η) (hs : Stable P L ls)
    {s v t : σ} {xs ys : List E} {js : List (Fin as.length)}
    (hw : P.walk s xs) (hd : xs.map P.time <:+: List.finRange m)
    (hr : Ranks ls xs) (hc : Against P p η xs ls)
    (hy : Chain P L as v t (P.finish s xs) ys js) :
    ∃ zs ks, Chain P L as v t s (zs++ys) ks ∧ zs.map P.time = xs.map P.time ∧
      L.Equiv P xs zs ∧ score P p ls η xs + paid (X := X) P as ys js ≤ paid (X := X) P as (zs++ys) ks := by
  by_cases hn : xs = []
  · subst xs
    refine ⟨[],js,hy,rfl,rfl,?_⟩
    simp [score,gain_nil,SlotGraph.pay]
  obtain ⟨j,⟨he,ht,hf⟩,hp⟩ := ha.best s xs hn hw hd hr _ hc
  have hb := ha.valid _ (List.get_mem as j)
  have heq : L.Equiv P xs (as.get j).steps :=
    hs s _ _ hw (he ▸ hb.path) hf.symm hd ht.symm hr hb.ranks
  have hne : (as.get j).steps ≠ [] := by
    intro h
    rw [h,List.map_nil] at ht
    exact hn (List.map_eq_nil_iff.mp ht.symm)
  refine ⟨(as.get j).steps,j::js,Chains.Decomp.row he hne ?_,ht,heq,?_⟩
  · rw [program_finish]
    change Chain P L as v t (P.finish s (as.get j).steps) ys js
    rwa [hf]
  · rw [paid,paid,SlotGraph.pay_append,Chains.credit,Chains.credit,List.map_cons,List.sum_cons]
    change _ ≤ _ + (X.value (as.get j).body.tasks + _)
    linarith only [hp]

theorem replace (ha : Table P ls as η) (hs : Stable P L ls)
    (v : σ) (s : σ) (es : List E) (hw : P.walk s es)
    (hd : es.map P.time <:+: List.finRange m) (hr : Ranks (L::ls) es)
    (hc : Against P p η es ls) (hav : Avoid P p L ls es) :
    ∃ zs ks, Chain P L as v (P.finish s es) s zs ks ∧ zs.map P.time = es.map P.time ∧
      L.Equiv P es zs ∧ score P p ls η es ≤ paid (X := X) P as zs ks := by
  rcases split L ls es hr with h|⟨xs,e,ys,he,hx,hk,hy⟩
  · have hn : Chain P L as v (P.finish s es) (P.finish s es) [] [] :=
      Chains.Decomp.nil (decide_eq_true rfl)
    obtain ⟨zs,ks,hc',ht,heq,hp⟩ := prepend ha hs hw hd h hc hn
    rw [List.append_nil] at hc' hp
    exact ⟨zs,ks,hc',ht,heq,by simpa [paid,SlotGraph.pay,Chains.credit] using hp⟩
  · subst es
    obtain ⟨hwx,hwy⟩ := (P.walk_append _ _ _).mp hw
    rw [SlotGraph.walk] at hwy
    have hd' := hd
    rw [List.map_append,List.map_cons] at hd'
    have hdx := List.infix_append_left.trans hd'
    have hdy : ys.map P.time <:+: List.finRange m := by
      exact (List.suffix_cons _ _).isInfix.trans (List.infix_append_right.trans hd')
    have hn := hd.sublist.nodup (List.nodup_finRange _)
    have sx : xs ⊆ xs ++ e::ys := fun _ h => List.mem_append_left _ h
    have sy : ys ⊆ xs ++ e::ys := fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    obtain ⟨us,js,hu,htu,heu,hpu⟩ :=
      replace ha hs v (P.dst e) ys hwy.2 hdy hy (hc.restrict hn sy) (hav.restrict sy)
    have hh : Chain P L as v (P.finish (P.dst e) ys) (P.finish s xs) (e::us) js :=
      Chains.Decomp.solo hwy.1 hk hu
    obtain ⟨zs,ks,hz,htz,hez,hpz⟩ := prepend ha hs hwx hdx hx (hc.restrict hn sx) hh
    refine ⟨zs++e::us,ks,?_,?_,?_,?_⟩
    · rw [SlotGraph.finish_append,SlotGraph.finish]
      exact hz
    · rw [List.map_append,List.map_append,List.map_cons,List.map_cons,htz,htu]
    · unfold Level.Equiv at *
      rw [List.map_append,List.map_append,List.map_cons,List.map_cons,hez,heu]
    · apply le_trans _ hpz
      rw [score,SlotGraph.pay_append,gain_split hk hav hd,score,paid]
      unfold score paid at hpu
      simp only [SlotGraph.pay,List.map_cons,List.sum_cons] at hpu ⊢
      linarith only [hpu]
termination_by es.length
decreasing_by simp [he]; omega

end SAP.Cells.Levels
