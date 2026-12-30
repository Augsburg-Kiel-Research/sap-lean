/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadStep

@[expose] public section

/-! Each greedy address is the sum of at most one more input quantity per iteration. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source}
    {L U : ∀ x, (D x).Label → ℚ} {s : ∀ x, Finset (D x).Label}
    {a : ∀ x, Answer (D x).Label} {i : ∀ x, (D x).Label} {v : Ω → ℚ}

namespace Greedy

variable (F : Source) (l u : F.Label → ℚ) (t : Finset F.Label)

def current (j : ℕ) := stage F.X l u (t,Instance.skip) j

def terms (w : ℚ) (j : ℕ) := ∃ xs : List ℚ, xs.length ≤ j ∧ xs.sum = w ∧
  ∀ r ∈ xs, bits r ≤ bits (F.tab l) + bits (F.tab F.X.height)

theorem terms_more {z : ℚ} {n : ℕ} (h : terms F l z n) : terms F l z (n+1) := by
  obtain ⟨xs,hx,he,hb⟩ := h
  exact ⟨xs,Nat.le_succ_of_le hx,he,hb⟩

theorem terms_place (q : Answer F.Label) (j : ℕ)
    (h : ∀ i, terms F l (q.addr i) j) (i k : F.Label) :
    terms F l ((Broad.take F.X l u q i).addr k) (j+1) := by
  unfold Broad.take
  split
  next hn =>
    simp only [Broad.place]
    split
    · have hm := (mem_filter.mp (min'_mem _ hn)).1
      rcases mem_insert.mp hm with he|hr
      · rw [he]
        exact ⟨[l i],by simp,by simp,fun r h => by
          rw [List.mem_singleton.mp h]
          exact Nat.le_add_right_of_le (bits_mem (List.mem_map_of_mem (F.all i)))⟩
      obtain ⟨b,_,he⟩ := mem_image.mp hr
      obtain ⟨xs,hx,hv,hb⟩ := h b
      refine ⟨F.X.height b :: xs,by simpa using hx,?_,?_⟩
      · rw [List.sum_cons,hv,add_comm]
        exact he
      intro r h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_left_of_le (bits_mem (List.mem_map_of_mem (F.all b)))
      exact hb _ h
    exact terms_more F l (h k)
  exact terms_more F l (h k)

theorem terms_current (j : ℕ) (i : F.Label) :
    terms F l ((current F l u t j).2.addr i) j := by
  induction j generalizing i with
  | zero => exact ⟨[],le_rfl,rfl,by simp⟩
  | succ j ih =>
    change terms _ _ ((advance F.X l u (current F l u t j)).2.addr i) _
    unfold advance
    split
    · exact terms_place F l u _ j ih _ _
    exact terms_more F l (ih _)

def setLimit (F : Source) := F.ids.length * (2 * bits (F.ids.map F.job) + 1)

theorem set_bits : bits (pack F.key t) ≤ setLimit F := by
  apply bits_map
  · rw [ordered_length,← F.card]
    exact card_le_univ _
  exact fun b _ => bits_mem (List.mem_map_of_mem (F.all b))

def cap (c d : ℕ) :=
  let b := bits (F.tab l) + bits (F.tab F.X.height)
  let a := c * (F.ids.length*(2*b+1)+1)^d
  2*setLimit F+1 + F.ids.length*(2*(3+a)+1)

theorem state_bits {c d : ℕ} (h : SumSize c d) (j : ℕ) (hj : j ≤ t.card) :
    bits (encode F (current F l u t j)) ≤ cap F l c d := by
  rw [encode,bits_pair]
  apply Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (set_bits F _)) le_rfl)
  apply F.answer_bits
  intro i
  obtain ⟨xs,hx,he,hb⟩ := terms_current F l u t j i
  rw [← he]
  exact (h xs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
    (bits_list (hx.trans (hj.trans ((card_le_univ _).trans_eq F.card))) hb) _) _))

theorem setLimit_run (h : HasInput e D) :
    Runs e (fun x => setLimit (D x)) :=
  h.num.times (((Runs.const 2).times h.ids.length).plus (.const 1))

theorem cap_run (h : HasInput e D) (hl : HasTab e D L) (c d : ℕ) :
    Runs e (fun x => cap (D x) (L x) c d) := by
  have hh : HasTab e D (fun x => (D x).X.height) := h.tab _ HasJobs.item.height
  have b := hl.length.plus hh.length
  have a := (Runs.const c).times (((h.num.times (((Runs.const 2).times b).plus
    (.const 1))).plus (.const 1)).powN d)
  exact (((Runs.const 2).times (setLimit_run h)).plus (.const 1)).plus
    (h.num.times (((Runs.const 2).times ((Runs.const 3).plus a)).plus (.const 1)))

theorem solve (h : HasInput e D) (hl : HasTab e D L) (hu : HasTab e D U)
    (hs : Jobs e D s) :
    HasAnswer e D (fun x => greedy (D x).X (L x) (U x) (s x)) := by
  let f := fun x j => encode (D x) (current (D x) (L x) (U x) (s x) j)
  let n := fun x => (s x).card
  have step : Runs (iterInput e n f) (fun u => f u.w (u.i+1)) :=
    next (D := fun u : Lap n => D u.w) (q := fun u : Lap n => current (D u.w) (L u.w) (U u.w) (s u.w) u.i)
      h.outer hl.outer hu.outer Runs.prev
  obtain ⟨c,d,hc⟩ := sumSize
  apply ((Runs.iter (HasSet.card hs) f (hs.pair h.skip) step (cap_run h hl c d).bound
    (fun x j hj => state_bits (D x) _ _ _ hc j hj)).snd).congr
  intro x
  exact congrArg (D x).answer (process_eq _ _ _ (s x,Instance.skip) _).symm

end Greedy
end SAP.Runtime.Low
