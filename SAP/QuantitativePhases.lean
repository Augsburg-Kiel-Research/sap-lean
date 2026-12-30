/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeRanks

@[expose] public section

/-!
# Alternating reflections with a uniform phase

A phase is uniform modulo twice the period. Within this cycle delete
positions zero and K and reflect the second half. Delete the leaves
of a cut parent too. Every task is thereby deleted in exactly two
phases, so the expected deletion cost is the full row value divided
by K. In the remaining positions adjacent indices have equal parity.
-/
namespace SAP.Quantitative.Rows.Phase
open Finset Shifts

def residue (K p n : ℕ) := (p+n) % (2*K)

def survives (K r : ℕ) : Prop := r ≠ 0 ∧ r ≠ K

instance (K r : ℕ) : Decidable (survives K r) := by unfold survives; infer_instance

def side (K r : ℕ) := decide (r < K)

def success (K d : ℕ) (c : Bool) (r : ℕ) : Prop :=
  let z := if c then K else 2*K
  r < z ∧ z < r+d

instance (K d : ℕ) (c : Bool) (r : ℕ) : Decidable (success K d c r) := by
  unfold success
  dsimp only
  infer_instance

theorem success_count {K d : ℕ} (hd : d ≤ K) (c : Bool) :
    ((range (2*K)).filter (success K d c)).card = d-1 := by
  let z := if c then K else 2*K
  let f (i : ℕ) := z-d+1+i
  have he : (range (2*K)).filter (success K d c) = (range (d-1)).image f := by
    have hz : K ≤ z ∧ z ≤ 2*K := by unfold z; split <;> omega
    ext r
    simp only [mem_filter,mem_range,success,mem_image,f]
    change r < 2*K ∧ r < z ∧ z < r+d ↔ ∃ i < d-1, z-d+1+i = r
    constructor
    · intro h
      exact ⟨r-(z-d+1),by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [he,card_image_of_injective _ (fun i j h => by unfold f at h; omega),card_range]

theorem survives_count {K : ℕ} (hK : 0 < K) :
    ((range (2*K)).filter (survives K)).card = 2*K-2 := by
  have he : (range (2*K)).filter (survives K) = range (2*K) \ {0,K} := by
    ext r
    simp [survives]
  have hs : ({0,K} : Finset ℕ) ⊆ range (2*K) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  rw [he,card_sdiff_of_subset hs,card_range,card_insert_of_notMem,card_singleton]
  simpa using hK.ne

variable {K p n m d r : ℕ} {c : Bool}

theorem shift (K p n d : ℕ) :
    residue K p (n+d) = (residue K p n+d)%(2*K) := by
  rw [residue,residue,Nat.mod_add_mod,add_assoc]

theorem adjacent (hK : 0 < K) (h : survives K (residue K p (n+1))) :
    side K (residue K p n) = side K (residue K p (n+1)) := by
  have hlt : residue K p n < 2*K := Nat.mod_lt _ (by omega)
  rw [shift] at h ⊢
  unfold survives at h
  have hl : residue K p n+1 < 2*K := by
    by_contra! hh
    have he : residue K p n+1 = 2*K := by omega
    rw [he,Nat.mod_self] at h
    exact h.1 rfl
  rw [Nat.mod_eq_of_lt hl] at h ⊢
  unfold side
  exact decide_eq_decide.mpr (by omega)

theorem success_sides (hd : d ≤ K) (h : success K d c r) :
    side K r = c ∧ side K ((r+d)%(2*K)) = !c := by
  cases c <;> simp only [success,side,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp only [Bool.not_false,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [Bool.not_true,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

theorem rotate_count {B : ℕ} (hB : 0 < B) (a : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((range B).filter (fun p => f ((p+a)%B))).card = ((range B).filter f).card := by
  have h := rotate hB a (fun r => if f r then 1 else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

variable {ι : Type} [LinearOrder ι] (X : Instance ι) (rows : Answer ι)

def keep (K p : ℕ) :=
  rows.tasks.filter (fun i => survives K (residue K p (parentIndex X rows i)))

def orientation (K p : ℕ) (i : ι) := side K (residue K p (parentIndex X rows i))

def trial (K p : ℕ) :=
  stack X (orient X rows (keep X rows K p) (orientation X rows K p))

variable {X rows} {i j k : ι}

theorem agree (hr : Flush X rows) (hK : 0 < K)
    (hi : i ∈ keep X rows K p) (hj : j ∈ keep X rows K p) (hm : X.Meet i j) :
    orientation X rows K p i = orientation X rows K p j := by
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  unfold orientation
  rcases index_of_meet hr hi hj hm with h | ⟨hs,ht,h⟩
  · rw [h]
  rw [self_index hr hs] at h₁ ⊢
  rw [self_index hr ht] at h₂ ⊢
  rcases h with h | h
  · rw [h] at h₂ ⊢
    exact adjacent hK h₂
  · rw [h] at h₁ ⊢
    exact (adjacent hK h₁).symm

theorem valid (hr : Flush X rows) (hK : 0 < K) (p : ℕ) :
    X.Valid (trial X rows K p) :=
  (hr.orient (show keep X rows K p ⊆ rows.tasks from filter_subset _ _)
    (fun _ hi _ hj => agree hr hK hi hj)).stacked

def Clear (X : Instance ι) (rows : Answer ι) (K p : ℕ) (i : ι) : Prop :=
  ∀ j ∈ (trial X rows K p).tasks, X.Meet i j →
    (trial X rows K p).addr j + X.height j ≤ X.capacity - width X rows i

instance (X : Instance ι) (rows : Answer ι) (K p : ℕ) (i : ι) :
    Decidable (Clear X rows K p i) := by unfold Clear; infer_instance

theorem clear_of_sides (hr : Flush X rows) (hK : 0 < K)
    (hl : Left X rows i j (width X rows i)) (hu : Right X rows i k (width X rows i))
    (hj : orientation X rows K p j = decide (rows.addr j = 0))
    (hk : orientation X rows K p k = decide (rows.addr k = 0)) :
    Clear X rows K p i := by
  intro z hz hm
  have hb := width_slack X rows i
  apply hr.offers (show keep X rows K p ⊆ rows.tasks from filter_subset _ _)
    (fun _ h _ h' => agree hr hK h h') hb _ hz hm
  intro w _ hw
  rcases hw.side hb with h | h
  · rw [left_unique hr hb h hl]
    exact hj.symm
  · rw [right_unique hr hb h hu]
    exact hk.symm

theorem clear_count (hr : Flush X rows) (hK : 0 < K) (hi : Opposite X rows i)
    (hk : (touched X rows i).card ≤ K) :
    (touched X rows i).card - 4 ≤
      ((range (2*K)).filter (fun p => Clear X rows K p i)).card := by
  obtain ⟨j,k,hl,hu,hn⟩ := hi
  have hb := width_slack X rows i
  have ne : j ≠ k := fun he => hn (by rw [he])
  obtain ⟨h₁,h₂,h₃⟩ := danger_span hr hb hl hu ne
  let d := index X rows k - index X rows j
  let c := decide (rows.addr j = 0)
  have he : decide (rows.addr k = 0) = !c := by
    have inv : ∀ a b : Bool, a ≠ b → b = !a := by decide
    exact inv _ _ hn
  have hd : d ≤ K := h₂.le.trans hk
  let f := success K d c
  have count : ((range (2*K)).filter
        (fun p => f (residue K p (index X rows j)))).card = d-1 :=
    (rotate_count (show 0 < 2*K by omega) (index X rows j) f).trans (success_count hd c)
  have hd' : (touched X rows i).card - 4 ≤ d-1 := by unfold d; omega
  rw [← count] at hd'
  apply hd'.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  obtain ⟨ha,hb'⟩ := success_sides hd (show success K d c (residue K p (index X rows j)) from hf)
  refine mem_filter.mpr ⟨hp,clear_of_sides hr hK hl hu ?_ ?_⟩
  · rw [orientation,self_index hr (hl.danger.spine_mem hr hb)]
    exact ha
  · have eq : index X rows k = index X rows j + d := by unfold d; omega
    rw [orientation,self_index hr (hu.danger.spine_mem hr hb),eq,shift,he]
    exact hb'

end SAP.Quantitative.Rows.Phase
