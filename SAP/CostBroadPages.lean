/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadFrame

@[expose] public section

/-! Each subproblem is stored under its two rational endpoints. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {Ω Γ : Type 1} {R A S W : Type} [Code R] [Code A] [Code S] [Code W]
    {e : Ω → R} {P : Ω → Book S W}
    {a b c d : ∀ x, (P x).σ} {l r : Ω → ℚ} {G : Ω → Broad.Grid}
    {Q : Ω → Broad.Cell} {j i : ∀ x, (P x).D.Label}
    {v : Ω → ℚ} {k : Ω → ℕ} {n : Ω → ℤ}
    {u w : ∀ x, (P x).Bundle}
    {f g z : ∀ x, (P x).Item}
    {F : ∀ x, (P x).Pages} {p q t : ∀ x, (P x).Batch}

def Book.pages (B : Book S W) (G : Broad.Grid) (F : B.Pages) :=
  (G.points ×ˢ G.points).map fun z => (z,B.batch (F z))

abbrev HasPages (e : Ω → R) (P : Ω → Book S W) (G : Ω → Broad.Grid) (F : ∀ x, (P x).Pages) :=
  Runs e (fun x => (P x).pages (G x) (F x))

omit [Code A] in
private theorem read_pair {f : ℚ × ℚ → A} {l : List (ℚ × ℚ)} {t : ℚ × ℚ} (ht : t ∈ l) :
    (l.map fun r => (r,f r)).lookup t = some (f t) := by
  induction l with
  | nil => simp at ht
  | cons r rs ih =>
    by_cases h : t = r
    · simp [h]
    have := ih ((List.mem_cons.mp ht).resolve_left h)
    simp [List.lookup_cons,show (t == r) = false from beq_eq_false_iff_ne.mpr h,this]

theorem HasPages.readAt (h : HasPages e P G F) (hl : Runs e l) (hr : Runs e r)
    (hx : ∀ x, l x ∈ (G x).points) (hy : ∀ x, r x ∈ (G x).points) :
    Batch e P (fun x => F x (l x,r x)) := by
  apply ((h.lookup (hl.pair hr)).getD (.const [])).congr
  intro x
  dsimp only [Book.pages]
  rw [read_pair (f := fun z => (P x).batch (F x z)) (List.mem_product.mpr ⟨hx x,hy x⟩)]
  rfl

theorem HasBook.filled (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hv : Runs e v) (he : HasFour e Q) (hf : HasPages e P G F)
    (hl : Runs e l) (hr : Runs e r)
    (hx : ∀ x, l x ∈ (G x).points) (hy : ∀ x, r x ∈ (G x).points)
    (hq : ∀ x, Q x ∈ (G x).cells) :
    Batch e P (fun x => ((P x).trial (v x) (j x)).fill (F x) (l x) (r x) (Q x)) := by
  have hh (x : Ω) := (G x).mem (hq x)
  have he₁ := hf.readAt hl he.fst hx (fun x => (hh x).1)
  have he₂ := hf.readAt he.fst he.snd.fst (fun x => (hh x).1) (fun x => (hh x).2.1)
  have he₃ := hf.readAt he.snd.fst he.snd.snd.fst (fun x => (hh x).2.1) (fun x => (hh x).2.2.1)
  have he₄ := hf.readAt he.snd.snd.fst he.snd.snd.snd (fun x => (hh x).2.2.1)
    (fun x => (hh x).2.2.2)
  have he₅ := hf.readAt he.snd.snd.snd hr (fun x => (hh x).2.2.2) hy
  exact h.mergePool v j he₁ (h.mergePool v j (h.framePool hj hv he he₂ he₃ he₄) he₅)

theorem HasBook.compressed (h : HasBook e P) (hj : HasJob e (fun x => (P x).D) j)
    (hv : Runs e v) (hg : HasGrid e G) (hf : HasPages e P G F)
    (hl : Runs e l) (hr : Runs e r)
    (hx : ∀ x, l x ∈ (G x).points) (hy : ∀ x, r x ∈ (G x).points) :
    Batch e P (fun x => let T := (P x).trial (v x) (j x)
      T.compact (T.choices (G x) (F x) (l x) (r x))) := by
  let c := read (fun x => (G x).cells) e (fun _ => four)
  have he : HasFour c (fun u => u.item) := Runs.item _ _ _
  have hs := hg.cells.filter (fun x Q => decide (Q.inRange (l x) (r x)))
    ((hl.capture.le he.fst).conj (he.snd.snd.snd.le hr.capture))
  apply h.compress
  apply Scan.cons
  · apply Scan.mapTo hs
    exact h.capture.filled hj.capture hv.capture (Runs.item _ _ _) hf.capture
      hl.capture hr.capture (fun u => hx u.w) (fun u => hy u.w)
      (fun u => (List.mem_filter.mp u.mem).1)
  exact h.blankPool v j hl hr

theorem HasGrid.capture (h : HasGrid e G) {I : Ω → Type} {xs : ∀ x, List (I x)}
    {a : ∀ x, I x → A} :
    HasGrid (read xs e a) (fun u => G u.w) :=
  ⟨h.cells.capture,h.low.capture,h.high.capture⟩

end SAP.Runtime.Low
