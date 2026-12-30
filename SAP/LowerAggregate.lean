/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerLayout
public import SAP.LowerCopies

@[expose] public section

/-!
# Summing over the gaps

This is the all-end-tasks case of the soundness argument. The only list
hypothesis is the No promise. The geometric inputs are the slot and order
conditions of `Gap`, the partition of the cells and the available numbers
of selectors and rewards. The missing divider and guard profits are
accounted for explicitly.
-/

namespace SAP.Lower
open Finset

structure Partition (κ β : Type) [Fintype κ] (n D P : ℕ)
    (rank : ℕ → Fin (n+1)) (r : β → Fin (n+1)) where
  cells : Finset ℕ
  size : cells.card = n
  gap : κ → Gap β n D (fun i => (rank i).val) (fun i => (r i).val)
  cover : (univ.biUnion fun i => (gap i).cells) = cells
  disjoint : ∀ i j, i ≠ j → Disjoint (gap i).cells (gap j).cells
  early : (∑ i, (gap i).j) ≤ P
  late : (∑ i, (gap i).l) ≤ P
  cap : ∀ k, (∑ i, ((gap i).z.filter fun x => r x = k).card) ≤ 3

namespace Partition

variable {κ β : Type} [Fintype κ] {n D P : ℕ}
    {rank : ℕ → Fin (n+1)} {r : β → Fin (n+1)} (L : Partition κ β n D P rank r)

def selectors (i : κ) : ℕ := (L.gap i).j+(L.gap i).l
def occupied : Finset κ := univ.filter fun i => 0 < L.selectors i
def intervals : Finset (ℕ × ℕ) :=
  L.occupied.image fun i => ((L.gap i).first,(L.gap i).last+1)
def y : ℚ := (∑ i, L.selectors i : ℕ)*D/2
def Z : ℕ := ∑ i, (L.gap i).designated.card

theorem selectors_bound : (∑ i, L.selectors i) ≤ 2*P := by
  unfold selectors
  rw [sum_add_distrib]
  exact (Nat.add_le_add L.early L.late).trans (by omega)

theorem intervals_bound : L.intervals.card ≤ 2*P := by
  refine card_image_le.trans (le_trans ?_ L.selectors_bound)
  have he : L.occupied.card ≤ ∑ i ∈ L.occupied, L.selectors i := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2
  exact he.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

theorem blocked_eq :
    blocked L.cells id L.intervals = L.occupied.biUnion fun i => (L.gap i).cells := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, hm, _, hl, hr⟩ := mem_blocked.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_biUnion.mpr ⟨i,hi,((L.gap i).inside x).mpr ⟨hl,Nat.le_of_lt_succ hr⟩⟩
  · intro hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨hl,hr⟩ := ((L.gap i).inside x).mp hx'
    have hcell : x ∈ L.cells := L.cover ▸ mem_biUnion.mpr ⟨i,mem_univ i,hx'⟩
    exact mem_blocked.mpr ⟨_,mem_image_of_mem _ hi,hcell,hl,Nat.lt_succ_of_le hr⟩

theorem blocked_size : L.y ≤ (blocked L.cells id L.intervals).card := by
  have hd : (↑L.occupied : Set κ).PairwiseDisjoint (fun i => (L.gap i).cells) :=
    fun i _ j _ h => L.disjoint i j h
  have hs : (∑ i ∈ L.occupied, L.selectors i) = ∑ i, L.selectors i := by
    unfold occupied
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split <;> omega
  have hb : (∑ i, L.selectors i)*D ≤ 2*(blocked L.cells id L.intervals).card := by
    rw [L.blocked_eq,card_biUnion hd,← hs,sum_mul,mul_sum]
    exact sum_le_sum fun i _ => (L.gap i).slotT
  have hb' : (↑(∑ i, L.selectors i) : ℚ)*D ≤ 2*(blocked L.cells id L.intervals).card := by
    exact_mod_cast hb
  unfold y
  linarith

theorem y_bound (hPD : (P : ℚ)*D = p*n) : L.y ≤ p*L.cells.card := by
  have h := mul_le_mul_of_nonneg_right
    (show (↑(∑ i, L.selectors i) : ℚ) ≤ 2*P by exact_mod_cast L.selectors_bound)
    (show (0 : ℚ) ≤ D by positivity)
  unfold y
  rw [L.size]
  linarith

theorem Z_bound : L.Z ≤ reward rank (L.cells \ blocked L.cells id L.intervals) := by
  let d (i : κ) (k : Fin (n+1)) := ((L.gap i).designated.filter fun x => r x = k).card
  have he : L.Z = ∑ k, ∑ i, d i k := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => card_eq_sum_card_fiberwise
      (show Set.MapsTo r (↑(L.gap i).designated : Set β) (↑(univ : Finset (Fin (n+1))) : Set _) from
        fun _ _ => mem_univ _)
  rw [he]
  refine sum_le_sum fun k _ => le_min (le_trans ?_ (L.cap k)) ?_
  · exact sum_le_sum fun i _ => card_le_card (filter_subset_filter _ (L.gap i).designated_subset)
  let free (i : κ) := ((L.gap i).cells.filter fun x =>
    x ∉ blocked L.cells id L.intervals ∧ rank x = k)
  have hd : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint free :=
    fun i _ j _ h => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (L.disjoint i j h)
  have hc : univ.biUnion free = ((L.cells \ blocked L.cells id L.intervals).filter
      fun x => rank x = k) := by
    unfold free
    rw [← filter_biUnion, L.cover]
    ext x
    simp [and_assoc]
  rw [← hc, card_biUnion hd]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : 0 < L.selectors i
  · unfold d
    rw [(L.gap i).designated_empty hi]
    simp
  have hout (x) (hx : x ∈ (L.gap i).cells) : x ∉ blocked L.cells id L.intervals := by
    rw [L.blocked_eq]
    intro h
    obtain ⟨j,hj,hjx⟩ := mem_biUnion.mp h
    have hij : i ≠ j := by
      intro heq
      subst j
      exact hi (mem_filter.mp hj).2
    exact disjoint_left.mp (L.disjoint i j hij) hx hjx
  have hr : d i k ≤ ((L.gap i).cells.filter fun x => rank x = k).card := by
    simpa only [d,Fin.val_inj] using (L.gap i).designated_rank k.val
  refine hr.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hc',hr'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hc',hout x hc',hr'⟩

/-- The gap contribution includes the exact two selector profits and
subtracts the minimum number of missing divider or guard tasks. -/
def net (i : κ) : ℚ :=
  (L.gap i).count+(L.gap i).j*((D : ℚ)-1+slope*D/2)+(L.gap i).l*(-1+slope*D/2) -
  (((L.gap i).cells.card-1 : ℕ) : ℚ)

theorem net_bound : (∑ i, L.net i) ≤ 3*n+L.Z+slope*L.y := by
  have hnet (i : κ) : L.net i ≤
      3*(L.gap i).cells.card+(L.gap i).designated.card+slope*(L.selectors i*D)/2 := by
    have h : ((L.gap i).count : ℚ)+(L.gap i).j*D ≤
        3*(L.gap i).cells.card+(((L.gap i).cells.card-1 : ℕ) : ℚ) +
        (L.gap i).designated.card + ((L.gap i).j+(L.gap i).l) := by
      exact_mod_cast (L.gap i).local_bound.2
    unfold net selectors
    push_cast
    linarith
  have hd : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint (fun i => (L.gap i).cells) :=
    fun i _ j _ h => L.disjoint i j h
  have hsum : (∑ i, (L.gap i).cells.card) = n := by
    rw [← card_biUnion hd,L.cover,L.size]
  refine (sum_le_sum fun i _ => hnet i).trans (le_of_eq ?_)
  unfold Z y
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,hsum]
  simp only [Nat.cast_sum,div_eq_mul_inv,mul_sum,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem no_bound {γ : Type} [DecidableEq γ] {batch : ℕ → γ} {ξ value : ℚ} {n₀ : ℕ}
    (hc : Consecutive batch id)
    (hm : ∀ w, (L.cells.filter (fun i => batch i = w)).card ≤ n₀)
    (hno : NoPromise L.cells batch rank ξ)
    (hx : 100 ≤ ξ*n₀) (hP : (P : ℚ) = p*n₀) (hD : D = n₀^2) (hn : n = n₀*D)
    (hvalue : value ≤ (∑ i, L.net i)+3*((n : ℚ)-1)+2*u*n+3+2*v*n) :
    value ≤ (b+f+2*ξ)*n := by
  have hn' : (n : ℚ) = (n₀ : ℚ)*(n₀ : ℚ)^2 := by rw [hn,hD]; push_cast; rfl
  have hPD : (P : ℚ)*D = p*n := by rw [hP,hn]; push_cast; ring
  have hread := read_no hc hm hno L.intervals_bound L.blocked_size (L.y_bound hPD)
  rw [L.size] at hread
  refine no_transfer (Z := L.Z) (y := L.y) hx hP hn' ?_ ?_
  · exact (Nat.cast_le.mpr L.Z_bound).trans hread
  · linarith [L.net_bound]

end Partition
end SAP.Lower
