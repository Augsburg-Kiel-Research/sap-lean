/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAPKB.Exceptional
public import SAP.CellsMixed

@[expose] public section

/-! If none of these algorithms wins, small-task profit is bounded by
tall profit to within 100b, before either transport comparison. -/
namespace SAP.Quantitative.Cutoff
open Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (X : Instance ι) (k : ℕ) (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (tag : ι ↪ Fin (Fintype.card ι))

def initial := three X ids hn all fixed tag k ++ tests X k ids hn all ++ mixedOutputs X k ids hn all

theorem initial_valid (a : Answer ι) (ha : a ∈ initial X k ids hn all tag) : X.Valid a := by
  rcases List.mem_append.mp ha with h|h
  · rcases List.mem_append.mp h with h|h
    · exact three_valid X ids hn all fixed tag k a h
    · exact tests_valid X k ids hn all a h
  · exact mixed_valid X k ids hn all a h

variable {s : Finset ι} {y : ι → ℝ} {D : ι → Bool}
    (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
    (hs : Retained X k s) (hp : 0 < X.value s)
    (low : ∀ t, Covers X s (initial X k ids hn all tag) t → t ≤ 2+b)

include low in
theorem initial_upper {xs : List (Answer ι)}
    (h : ∀ a ∈ xs, a ∈ three X ids hn all fixed tag k) :
    ∀ t, Covers X s xs t → t ≤ 2+b := by
  intro t ht
  exact low t (extend X ht fun a ha => List.mem_append_left _ (List.mem_append_left _ (h a ha)))

include low hy hs in
theorem initial_near : ((classes X k s).mass hp).Near := by
  obtain ⟨l,m,r⟩ := scores X ids hn all tag k hy hp hs
  have hu := initial_upper X k ids hn all tag low
    (xs := three X ids hn all fixed tag k) (fun _ h => h)
  exact ⟨hu _ l,hu _ m,hu _ r⟩

include low hy hs hd in
theorem mixed_upper :
    let q := (classes X k s).mass hp
    Covers X s (initial X k ids hn all tag) (Transport.mixedScore (q := q)) ∧
      q.S ≤ q.H + 100*b := by
  let P := classes X k s
  have h := initial_near X k ids hn all tag hy hs hp low
  have hb : 0 ≤ b := by norm_num [b]
  have first := initial_upper X k ids hn all tag low (xs := firstOutputs X k ids hn all)
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
  have hm := (two_rows X k s y hs hy hp ids all _ (first_solve X k ids hn all) h first).2
  have hv (d : Bool) : share X s (Mixed.extras X k s y D d) ≤ 9*b := by
    have hu := initial_upper X k ids hn all tag low (xs := [thirdAnswer X k ids fixed tag])
      (fun _ h => List.mem_append_right _ h) _ (extra_recovery_score X k ids tag all d hy hd hp)
    linarith only [hu,h.c_low,hb]
  have hc : Covers X s (initial X k ids hn all tag) (Transport.mixedScore (q := P.mass hp)) :=
    extend X (mixed_score X k ids hn all s hs hy hd hp hm hv) (fun _ h => List.mem_append_right _ h)
  have he := low _ hc
  have ht := h.c_low
  unfold Transport.mixedScore at he
  unfold Mass.C at ht
  exact ⟨hc,by linarith only [he,ht,h.J_bounds.2,hb]⟩

end SAP.Quantitative.Cutoff
