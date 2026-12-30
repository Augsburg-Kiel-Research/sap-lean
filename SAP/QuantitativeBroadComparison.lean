/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadClaim

@[expose] public section

/-!
# Guarantee for the computed dissection

The recursive comparison uses at most one level per name, even
when the dyadic exponents are very far apart.
-/
namespace SAP.Quantitative.Trim.Broad.Trial
open Finset

theorem clip_count {a b c d k : ℕ} (h : k ≤ a + (b + c)) (hk : k ≤ d) :
    k ≤ min d (a + min d (min d b + c)) := by omega

variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]
    {T : Trial ι σ W} {G : Grid} {read : ℚ → σ} {C : ι → Cell} {s : Finset ι}
    {d : ℕ} {l r : ℚ}

theorem Claim.gain (h : T.Claim G read C s) (hl : l ∈ G.points) (hr : r ∈ G.points)
    (hle : l ≤ r) (hd : s.card ≤ d) (hs : ∀ i ∈ s, (C i).inRange l r) :
    T.Gain l r (T.compute G d (l,r)) read (T.score s) := by
  induction d generalizing l r s with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)]
    simpa [score] using (zero (T := T) (d := 0) (read := read) hl hr hle)
  | succ d ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · simpa [score] using (zero (T := T) (d := d+1) (read := read) hl hr hle)
    obtain ⟨i,hi,hi'⟩ := exists_max_image s (fun j => (C j).n) hs'
    let Q := C i
    have hm : Q ∈ G.cells := h.listed _ hi
    have hq : Q.inRange l r := hs _ hi
    obtain ⟨h₀,h₁,h₂,h₃⟩ := G.mem hm
    let F := T.compute G d
    have recGain (a b : ℚ) (ha : a ∈ G.points) (hb : b ∈ G.points) (hab : a ≤ b)
        (hn : ¬Q.inRange a b) :
        T.Gain a b (F (a,b)) read (T.score (region C s a b)) :=
      ih (h.restrict (filter_subset _ _)) ha hb hab
        (Nat.le_of_lt_succ ((smaller hi hn).trans_le hd))
        (fun _ hj => (mem_filter.mp hj).2)
    have hL := recGain l Q.l hl h₀ hq.1 fun hu => Q.lr.not_ge hu.2
    have hA := recGain Q.l Q.s h₀ h₁ Q.ls.le fun hu => (Q.st.trans Q.tr).not_ge hu.2
    have hB := recGain Q.s Q.t h₁ h₂ Q.st.le fun hu => Q.ls.not_ge hu.1
    have hC := recGain Q.t Q.r h₂ h₃ Q.tr.le fun hu => (Q.ls.trans Q.st).not_ge hu.1
    have hR := recGain Q.r r h₃ hr hq.2 fun hu => Q.lr.not_ge hu.1
    have hF := hA.frame hB hC (h.local_score (Q := Q)) (h.middle Q)
    have ht := hL.merge (hF.merge hR Q.lr.le hq.2) hq.1 (Q.lr.le.trans hq.2)
    have hg : T.Gain l r (T.fill F l r Q) read (T.score s) :=
      ht.mono (clip_count (h.cover hs hi hi') h.cap)
    have hv : T.Safe l r (T.fill F l r Q) :=
      (safe hl h₀ hq.1).merge (((safe h₀ h₁ Q.ls.le).frame (safe h₁ h₂ Q.st.le)
        (safe h₂ h₃ Q.tr.le)).merge (safe h₃ hr hq.2) Q.lr.le hq.2) hq.1 (Q.lr.le.trans hq.2)
    rw [succ hl hr]
    exact hg.compact hv (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨Q,List.mem_filter.mpr ⟨hm,decide_eq_true hq⟩,rfl⟩))

theorem Claim.run (h : T.Claim G read C s) :
    T.Gain G.l G.r (T.run G) read (T.score s) := by
  apply h.gain G.l_mem G.r_mem G.lr (card_le_univ s)
  intro i hi
  have hh := G.mem (h.listed i hi)
  exact ⟨G.left hh.1,G.right hh.2.2.2⟩

end SAP.Quantitative.Trim.Broad.Trial
