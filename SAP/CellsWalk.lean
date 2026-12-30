/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSlotOutput

@[expose] public section

/-!
# Fragments of a slot path

Separate chronological indexing from the checks at the two ends of
a path fragment. This lets a run be spliced in as a whole.
-/
namespace SAP.Cells.SlotGraph

variable {ι σ E : Type} {m k q : ℕ} (P : SlotGraph ι σ E m k q)

def finish (s : σ) : List E → σ
  | [] => s
  | e::es => finish (P.dst e) es

def walk (s : σ) : List E → Prop
  | [] => True
  | e::es => e ∈ P.edges (P.time e) s ∧ walk (P.dst e) es

def Chain (s : σ) (es : List E) := P.walk s es ∧ P.accepts (P.finish s es)

theorem finish_append (s : σ) (xs ys : List E) :
    P.finish s (xs ++ ys) = P.finish (P.finish s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => exact ih _

theorem walk_append (s : σ) (xs ys : List E) :
    P.walk s (xs ++ ys) ↔ P.walk s xs ∧ P.walk (P.finish s xs) ys := by
  induction xs generalizing s with
  | nil => simp [walk,finish]
  | cons e xs ih => rw [List.cons_append,walk,ih,walk,finish,and_assoc]

theorem chain_append (s : σ) (xs ys : List E) :
    P.Chain s (xs ++ ys) ↔ P.walk s xs ∧ P.Chain (P.finish s xs) ys := by
  rw [Chain,walk_append,finish_append,Chain,and_assoc]

theorem chain_nil (s : σ) : P.Chain s [] ↔ P.accepts s :=
  and_iff_right trivial

theorem chain_cons (s : σ) (e : E) (es : List E) :
    P.Chain s (e::es) ↔ e ∈ P.edges (P.time e) s ∧ P.Chain (P.dst e) es := by
  rw [Chain,walk,finish,Chain,and_assoc]

theorem route_iff (ts : List (Fin m)) (s : σ) (es : List E) :
    P.Route ts s es ↔ es.map P.time = ts ∧ P.Chain s es := by
  induction ts generalizing s es with
  | nil =>
    cases es <;> simp [Route,chain_nil]
  | cons t ts ih =>
    cases es with
    | nil => simp [Route]
    | cons e es =>
      rw [Route,ih,List.map_cons,List.cons.injEq,chain_cons]
      constructor
      · rintro ⟨he,h,hc⟩
        obtain rfl := P.timestamp _ _ _ he
        exact ⟨⟨rfl,h⟩,he,hc⟩
      · rintro ⟨⟨rfl,h⟩,he,hc⟩
        exact ⟨he,h,hc⟩

theorem pay_append (xs ys : List E) :
    P.pay (xs ++ ys) = P.pay xs + P.pay ys := by simp [pay]

end SAP.Cells.SlotGraph
