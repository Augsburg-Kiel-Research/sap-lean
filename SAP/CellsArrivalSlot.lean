/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsArrivalOutput
public import SAP.CellsWalk

@[expose] public section

/-! A permission can equivalently be checked on the actual first slot and all subsequent active slots. -/
namespace SAP.Cells
namespace Arrival
open SlotGraph Quantitative.Path.Slots Quantitative.Path.Sweep

variable {ι σ E ν : Type} {X : Instance ι} {m k : ℕ}
    (T : Schedule X m) (P : SlotGraph ι σ E m k 0) (B : Arrival ι E ν k)

def permits (i : ι) (c : Fin k) (es : List E) :=
  P.allow i c ∧
  (∀ e ∈ es, (P.time e).val = T.first i → B.allow i (B.observe e) c) ∧
  ∀ e ∈ es, Here T i (P.time e).val → P.offer e c

theorem at_slot {i : ι} {es : List E} {e : E}
    (ho : es.Pairwise fun e f => P.time e < P.time f)
    (he : e ∈ es) (ht : (P.time e).val = T.first i) :
    (es.dropWhile fun f => decide ((P.time f).val < T.first i)).head? = some e := by
  induction es with
  | nil => contradiction
  | cons f es ih =>
    obtain ⟨hl,hu⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp he with rfl|he
    · simp [ht]
    have hh : (P.time f).val < T.first i := (Fin.lt_def.mp (hl e he)).trans_eq ht
    simpa [hh] using ih hu he

theorem admit_iff {i : ι} {c : Fin k} {es : List E} {s : σ}
    (h : P.Route (List.finRange m) s es) : B.admit T P i c es ↔ B.permits T P i c es := by
  have hd := ((P.route_iff _ _ _).mp h).1
  have ho : es.Pairwise fun e f => P.time e < P.time f :=
    List.pairwise_map.mp (hd.symm ▸ (List.sortedLT_finRange m).pairwise)
  rw [admit,permits]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · intro ht e he hh
    rw [at_slot T P ho he hh] at ht
    exact ht
  intro ht
  let t : Fin m := ⟨T.first i,(T.length i).trans_lt (T.ends _)⟩
  have hm : t ∈ es.map P.time := hd.symm ▸ List.mem_finRange t
  obtain ⟨e,he,hh⟩ := List.mem_map.mp hm
  have he' : (P.time e).val = T.first i := congrArg Fin.val hh
  rw [at_slot T P ho he he']
  exact ht _ he he'

end Arrival

end SAP.Cells
