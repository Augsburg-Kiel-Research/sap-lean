/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Regions

@[expose] public section

/-! The third algorithm uses only input data and the bounds on depth,
windows, walls and branching. Neither a packing nor a dissection is an
input to the program. -/
namespace SAP.Quantitative.Cutoff
open Contact Dissection Contact.Drawing

structure Limits where
  depth : ℕ
  windows : ℕ
  sides : ℕ
  degree : ℕ

variable {ι : Type} (X : Instance ι) (k : ℕ) (ids : List ι) (g : Limits)

def outer := Contact.positions σ (ids.map X.height) g.depth

def places := candidates X ids (outer X ids g)
  (largeList X (limitHeight X k) ids (outer X ids g) (q X k))

def placeBound (k n : ℕ) (g : Limits) :=
  let z := (n * Contact.count σ+1)*(n+1)^g.depth
  n * (((z*n+1)*(n+1)^(Slit.count 1 (D k)) + z + z)*n)

theorem places_length : (places X k ids g).length ≤ placeBound k ids.length g := by
  have he : (outer X ids g).length = (ids.length * Contact.count σ+1)*(ids.length+1)^g.depth :=
    by rw [outer,Contact.size,List.length_map]
  apply (candidate_count X ids _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add _ he.le
  apply Nat.add_le_add _ he.le
  have h := large_length X (limitHeight X k) ids (outer X ids g) (q X k)
  rw [← (counts X k).1,← he]
  exact h

def widthBound (k : ℕ) (g : Limits) := 1 + g.sides * rate 1 (D k) σ

theorem width_eq : widthBound k g = 1 + g.sides * rate X.capacity (limitHeight X k) σ := by
  have e : X.capacity / (D k * X.capacity) = 1 / D k := by
    rw [← div_div, div_right_comm, div_self X.cap_pos.ne']
  rw [widthBound,limitHeight,rate,rate,e]

variable [Fintype ι] [DecidableEq ι] (tag : ι ↪ Fin (Fintype.card ι))

def table := Drawing.menu (places X k ids g) tag g.windows g.sides (widthBound k g) g.degree
def thirdAnswer := (table X k ids g tag).solve (data X) (frame (places X k ids g))

theorem third_valid : X.Valid (thirdAnswer X k ids g tag) :=
  Menu.valid _ _ _

def Cuts := Partitionable (places X k ids g) tag (table X k ids g tag)
  (frame (places X k ids g)) g.sides (e/4)

def Trimmed (s : Finset ι) (y : ι → ℝ) :=
  let P := classes X k s
  Trim X (low P y) y σ e g.depth ∧ Trim X (high P y) (reflect X y) σ e g.depth

omit [Fintype ι] [DecidableEq ι] in
theorem third_params (s : Finset ι) :
    let P := classes X k s
    2*P.r < P.d ∧ P.d+P.r ≤ X.capacity ∧ 2*P.r < X.capacity := by
  have hp := (trial k X.cap_pos).1
  obtain ⟨hl,_,hu⟩ := residual_bounds X k s
  have h := mul_le_mul_of_nonneg_right (bands k) X.cap_pos.le
  have hd := mul_le_mul_of_nonneg_right (limit k) X.cap_pos.le
  change _ ≤ band k*X.capacity at hl
  change 2*(band k*X.capacity) < X.capacity at hu
  dsimp only
  change 2*_ < D k*X.capacity ∧ D k*X.capacity+_ ≤ X.capacity ∧ _
  constructor
  · linarith only [h,hl,hp.narrow,hp.margin]
  constructor
  · linarith only [hl,hu,hd,X.cap_pos]
  · linarith only [hl,hu]

theorem third_covered (all : ∀ i, i ∈ ids) (cuts : Cuts X k ids g tag)
    (s : Finset ι) (y : ι → ℝ) (hy : X.Fits s y) (hp : 0 < X.value s)
    (ht : Trimmed X k g s y) :
    Covers X s [thirdAnswer X k ids g tag] ((classes X k s).mass hp).C := by
  let P := classes X k s
  obtain ⟨hr,hm,hu⟩ := third_params X k s
  have hd : 0 < P.d := (trial k X.cap_pos).1.medium
  have hs : 0 < P.τ := (Rat.cast_pos (K := ℝ)).mp (by
    change 0 < (σ:ℝ)
    rw [cast_σ]; exact sigma_pos)
  have hs' : P.τ ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by
    change (σ:ℝ) ≤ ((1:ℚ):ℝ)
    rw [cast_σ,Rat.cast_one]; exact sigma_lt_one.le)
  have he : 0 ≤ e := by norm_num [e,n]
  have he' : e ≤ 1 := by norm_num [e,n]
  apply cover_C P hp
  apply Contact.third_score (P := P) (y := y) (q := q X k) (K := g.depth)
    (table X k ids g tag) (frame (places X k ids g)) ids hy hu
    (by change 2*P.r < P.d at hr; linarith only [hr,hd]) hd hm (trial k X.cap_pos).1.count hs he he'
    all ht.1 ht.2 rfl (fun p h => List.mem_toFinset.mpr h)
  exact isolates (P := P) ⟨y,hy⟩ hd hm hs hs' hr (width_eq X k g).symm.le cuts

end SAP.Quantitative.Cutoff
