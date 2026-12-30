/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadMerge

@[expose] public section

/-!
# Finite bottom-up search for a dissection

All cuts are among the four coordinates of some candidate cell
or the two exterior bounds. The table for the next depth replaces
every recursive call by a lookup in the preceding table.
-/
namespace SAP.Quantitative.Trim.Broad

structure Grid where
  cells : List Cell
  low : ℚ
  high : ℚ

namespace Grid
variable (G : Grid)
def points := G.low :: G.high :: G.cells.flatMap fun Q => [Q.l,Q.s,Q.t,Q.r]

theorem low_mem : G.low ∈ G.points := List.mem_cons_self
theorem high_mem : G.high ∈ G.points := List.mem_cons_of_mem _ List.mem_cons_self

theorem mem {Q : Cell} (hq : Q ∈ G.cells) :
    Q.l ∈ G.points ∧ Q.s ∈ G.points ∧ Q.t ∈ G.points ∧ Q.r ∈ G.points := by
  have hh (t : ℚ) (ht : t ∈ [Q.l,Q.s,Q.t,Q.r]) : t ∈ G.points :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hq,ht⟩))
  exact ⟨hh _ (by simp),hh _ (by simp),hh _ (by simp),hh _ (by simp)⟩

theorem inhabited : G.points.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr G.low_mem⟩

def l := G.points.toFinset.min' G.inhabited
def r := G.points.toFinset.max' G.inhabited

theorem left {t : ℚ} (ht : t ∈ G.points) : G.l ≤ t :=
  Finset.min'_le _ _ (List.mem_toFinset.mpr ht)
theorem right {t : ℚ} (ht : t ∈ G.points) : t ≤ G.r :=
  Finset.le_max' _ _ (List.mem_toFinset.mpr ht)
theorem l_mem : G.l ∈ G.points := List.mem_toFinset.mp (Finset.min'_mem _ _)
theorem r_mem : G.r ∈ G.points := List.mem_toFinset.mp (Finset.max'_mem _ _)
theorem lr : G.l ≤ G.r := G.left G.r_mem

end Grid

abbrev Table (ι σ W : Type) := ℚ × ℚ → Pool ι σ W

namespace Trial
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]
    (T : Trial ι σ W) (G : Grid)

def fill (F : Table ι σ W) (l r : ℚ) (Q : Cell) :=
  T.merge (F (l,Q.l)) (T.merge (T.frame Q (F (Q.l,Q.s)) (F (Q.s,Q.t)) (F (Q.t,Q.r)))
    (F (Q.r,r)))

def choices (F : Table ι σ W) (l r : ℚ) :=
  T.blank l r :: (G.cells.filter (fun Q => decide (Q.inRange l r))).map (T.fill F l r)

def compute : ℕ → Table ι σ W
  | 0 => Matrix.memo (G.points ×ˢ G.points) (fun p => T.blank p.1 p.2)
  | d+1 =>
    let F := compute d
    Matrix.memo (G.points ×ˢ G.points) (fun p => T.compact (T.choices G F p.1 p.2))

def run := T.compute G (Fintype.card ι) (G.l,G.r)

variable {T G} {d : ℕ} {l r : ℚ}

theorem init (hl : l ∈ G.points) (hr : r ∈ G.points) :
    T.compute G 0 (l,r) = T.blank l r := by
  rw [compute,Matrix.memo_eq (List.mem_product.mpr ⟨hl,hr⟩)]

theorem succ (hl : l ∈ G.points) (hr : r ∈ G.points) :
    T.compute G (d+1) (l,r) = T.compact (T.choices G (T.compute G d) l r) := by
  rw [compute,Matrix.memo_eq (List.mem_product.mpr ⟨hl,hr⟩)]

theorem safe (hl : l ∈ G.points) (hr : r ∈ G.points) (hle : l ≤ r) :
    T.Safe l r (T.compute G d (l,r)) := by
  induction d generalizing l r with
  | zero =>
    rw [init hl hr]
    exact safe_blank hle
  | succ d ih =>
    rw [succ hl hr]
    apply safe_compact
    intro P hP
    rcases List.mem_cons.mp hP with rfl|hP
    · exact safe_blank hle
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hP
    obtain ⟨hm,hc⟩ := List.mem_filter.mp hQ
    obtain ⟨h₀,h₁,h₂,h₃⟩ := G.mem hm
    have hh : Q.inRange l r := of_decide_eq_true hc
    exact (ih hl h₀ hh.1).merge (((ih h₀ h₁ Q.ls.le).frame (ih h₁ h₂ Q.st.le)
      (ih h₂ h₃ Q.tr.le)).merge (ih h₃ hr hh.2) Q.lr.le hh.2) hh.1 (Q.lr.le.trans hh.2)

theorem safe_run : T.Safe G.l G.r (T.run G) := safe G.l_mem G.r_mem G.lr

theorem zero {read : ℚ → σ} (hl : l ∈ G.points) (hr : r ∈ G.points) (hle : l ≤ r) :
    T.Gain l r (T.compute G d (l,r)) read 0 := by
  cases d with
  | zero => rw [init hl hr]; exact gain_blank
  | succ d => rw [succ hl hr]; exact gain_blank.compact (safe_blank hle) List.mem_cons_self

end Trial
end SAP.Quantitative.Trim.Broad
