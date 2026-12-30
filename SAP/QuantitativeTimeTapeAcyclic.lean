/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeCourse

@[expose] public section

/-! A strictly advancing frontier bounds even paths built by repeated joins. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

namespace PathSize
variable {E : Type} {T : Tape E}

def Advancing (T : Tape E) := ∃ f : Option E → ℚ,
  ∀ i ∈ T.edges, ∀ a, T.next i a → f (some i) < f a

theorem distinct (h : Advancing T) {a b : Option E} {w : List E} (hw : T.Walk a b w) :
    w.Nodup := by
  obtain ⟨f,hf⟩ := h
  suffices w.Nodup ∧ ∀ i ∈ w, f a ≤ f (some i) from this.1
  induction hw with
  | endAt => simp
  | @take i a b u hi ha _ ih =>
    have hh := hf i hi a ha
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hh.not_ge (ih.2 _ hm),ih.1⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hm
    · exact le_rfl
    · exact hh.le.trans (ih.2 _ hm)

theorem advancing (D : Source) (s : Finset D.Label) (C : Channel D.Label)
    (rev : Bool) (t : Time.State D.Label) (a : Option (Tile D.Label)) :
    Advancing (C.tape D.X s (direction D rev) t a) := by
  refine ⟨fun j => if rev then -((direction D rev).start t j).1 else ((direction D rev).start t j).1,?_⟩
  intro i hi b hn
  have he : (direction D rev).dst i = (direction D rev).start t b := of_decide_eq_true hn
  have hh := (Time.mem_edges (X := D.X) (all := s) (t := i) (List.mem_filter.mp hi).1).1.lt
  dsimp only
  rw [← he]
  cases rev
  · exact hh
  · exact neg_lt_neg hh

def cap (D : Source) (P : Tape (Tile D.Label)) :=
  P.edges.length * (2 * bits (chainCode D P.edges) + 1)

theorem path {D : Source} {P : Tape (Tile D.Label)} (h : Advancing P)
    {C : Channel D.Label} {a b : Option (Tile D.Label)} {l r : ℚ} {w : List (Tile D.Label)}
    (hw : (C.survey P).Path l r a b w) : bits (chainCode D w) ≤ cap D P := by
  have hlen {x y : Option (Tile D.Label)} (hx : P.Walk x y w) :
      bits (chainCode D w) ≤ cap D P := by
    have hm : w.toFinset ⊆ P.edges.toFinset := fun i hi =>
      List.mem_toFinset.mpr (hx.mem i (List.mem_toFinset.mp hi))
    have hh := card_le_card hm
    rw [List.toFinset_card_of_nodup (distinct h hx)] at hh
    exact bits_map (hh.trans (List.toFinset_card_le _))
      (fun i hi => bits_mem (List.mem_map_of_mem (hx.mem i hi)))
  unfold Channel.survey at hw
  split at hw
  · exact hlen (show P.Section (-r) (-l) b a w from hw).walk
  · exact hlen (show P.Section l r a b w from hw).walk

open Turing.MultiTapeTM

theorem limit (h : HasTape e D P) : Bound e (fun x => cap (D x) (P x)) :=
  (Scan.count h.edges).bound.mul (((PolyBounded.const 2).mul h.edges.size).add (.const 1))

end PathSize
end Low

end SAP.Runtime
