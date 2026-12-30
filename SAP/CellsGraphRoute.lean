/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGraphValid

@[expose] public section

/-! Following a fixed route in the compiled graph. Each task choice can
be made whenever its prescribed cell remains open on all future arcs
up to its last slot. -/

namespace SAP.Cells.Graph
open Game Planner Trace Finset Fixed.Config

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ}
    (C : Fixed.Config I m k) (G : Graph ι σ E k)
    (path : ι → E) (f : ι → Option (Fin k))

def routed : List ι → σ → Prop
  | [],_ => True
  | i::xs,v => path i ∈ G.edges i v ∧ routed xs (G.dst (path i))

def compatible (i j : ι) :=
  ∀ c, f i = some c → C.T.last i < G.limit (path j) c

def free (xs : List ι) (s : State C σ) : Prop :=
  ∀ p, s = some p → ∀ j ∈ xs, G.clear p.2.val (path j) = true

theorem next_free (i : ι) (xs : List ι) (c : Fin k)
    (hf : f i = some c) (hcomp : ∀ j ∈ xs, compatible C G path f i j)
    (p : σ × RecordState.State C.n m k)
    (hfree : free C G path (i::xs) (some p)) (b : Bool) :
    free C G path xs (takeNext C G p.2.val (path i) i c b) := by
  intro r hr j hj
  have hold := of_decide_eq_true (hfree p rfl j (List.mem_cons_of_mem _ hj))
  simp only [takeNext,next,admit] at hr
  split at hr
  · rw [Option.map_some,Option.some.injEq] at hr
    subst r
    rw [clear,decide_eq_true_eq]
    intro a
    simp only [RecordState.cap]
    split
    · by_cases he : a = c
      · subst a
        simp only [Trace.advance,arrival,RecordState.expire,RecordState.accept]
        exact max_le (hold _) (hcomp _ hj _ hf)
      · simpa [Trace.advance,arrival,he,RecordState.expire] using hold a
    · exact Nat.zero_le _
  · contradiction

def follow : List ι → State C σ → ℚ → (ι → Bool) → ℚ
  | [], s, v, _ => v + terminal C s
  | _::xs, none, v, bits => follow xs none v bits
  | i::xs, some (_,q), v, bits =>
    match f i with
    | none => follow xs (some (G.dst (path i),q)) (v + -G.loss (path i)) bits
    | some c => follow xs (takeNext C G q.val (path i) i c (bits i))
        (v+(I.profit i-G.loss (path i))) bits

def charge (xs : List ι) := (xs.map (G.loss ∘ path)).sum

theorem charge_nonneg (xs : List ι) : 0 ≤ charge G path xs :=
  List.sum_nonneg fun _ hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact G.nonneg _

theorem follow_lower (xs : List ι) (s : State C σ) (v : ℚ) (bits : ι → Bool) :
    v - charge G path xs - C.U ≤ follow C G path f xs s v bits := by
  induction xs generalizing s v with
  | nil =>
    have h := mul_nonneg (Nat.cast_nonneg (α := ℚ) C.T.ids.length) C.price
    cases s <;> simp [follow,terminal,charge,U,sub_eq_add_neg,h]
  | cons i xs ih =>
    simp only [charge,List.map_cons,List.sum_cons,Function.comp_apply] at *
    cases s with
    | none =>
      rw [follow]
      apply le_trans _ (ih _ _)
      linarith [G.nonneg (path i)]
    | some p =>
      obtain ⟨u,q⟩ := p
      rw [follow]
      cases f i <;> simp only <;> apply le_trans _ (ih _ _) <;> linarith [I.profit_nonneg i]

end SAP.Cells.Graph
