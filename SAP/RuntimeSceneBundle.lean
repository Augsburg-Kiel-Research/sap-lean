/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneBook

@[expose] public section

/-! # Recovering a complete witness from a sequence of chosen tiles -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {E : ∀ x, List (Scene.Step (D x).Label (m x))}
    {b : ∀ x, Scene.Step (D x).Label (m x)}
    {t : ∀ x, Scene.Record (D x).Label}
    {rs : ∀ x, List (Scene.Record (D x).Label)}
    {r : ∀ x, Scene.Region (D x).Label}
    {f : ∀ x, Scene.Frame (D x).Label}
    {F : ∀ x, Scene.Parcel (D x).Label}
    {g : Ω → ℤ} {v w : Ω → ℚ} {flag : Ω → Bool}

variable {n : Ω → ℕ} {i : ∀ x, (D x).Label}

private theorem first_frame {ι : Type} [DecidableEq ι] {m : ℕ} (E : List (Scene.Step ι m)) (t : ℕ) :
    (((E.filter fun b => decide (t < startTime b.dst)).map
      (fun b => b.saved.frame t)).headD ((Parcel.empty ι).frame t)) = (bundle E).frame t := by
  induction E with
  | nil => rfl
  | cons b E ih =>
    rw [bundle,List.filter_cons]
    by_cases h : t < startTime b.dst
    · simp [h,Parcel.join]
    simpa [h,Parcel.join] using ih

private theorem first_answer (D : Source) {m : ℕ} (E : List (Scene.Step D.Label m)) (i : D.Label) :
    (((E.filter fun b => decide (i ∈ b.saved.answer.tasks)).map
      (fun b => (true,b.saved.answer.addr i))).headD (false,0)) =
      (decide (i ∈ (bundle E).answer.tasks),(bundle E).answer.addr i) := by
  induction E with
  | nil => simp [bundle,Parcel.empty,Instance.skip]
  | cons b E ih =>
    rw [bundle,List.filter_cons]
    by_cases h : i ∈ b.saved.answer.tasks
    · simp [h,Parcel.join,Scene.concat,Cells.combine]
    simpa [h,Parcel.join,Scene.concat,Cells.combine] using ih

private theorem credit_sum {ι : Type} [DecidableEq ι] {m : ℕ} (E : List (Scene.Step ι m)) :
    (E.map (fun b => b.saved.credit)).sum = (bundle E).credit := by
  induction E with
  | nil => rfl
  | cons b E ih => rw [bundle,List.map_cons,List.sum_cons,ih]; rfl

theorem HasSweepSteps.frame (h : HasSweepSteps e D m E)
    (ht : Runs e n) (hlt : ∀ x, n x < m x) :
    HasView e D (fun x => (bundle (E x)).frame (n x)) := by
  let a := fun x => (D x).tile (m x)
  let c := read E e a
  have hc : HasSweepStep c (fun u => D u.w) (fun u => m u.w) (fun u => u.item) := item
  let y := fun x => (E x).filter (fun b => decide (n x < startTime b.dst))
  have hy : HasSweepSteps e D m y := Scan.filter h (fun x b => decide (n x < startTime b.dst))
    (ht.capture.ltN hc.dst.snd.fst)
  have hz : HasSweepStep (read y e a) (fun u => D u.w) (fun u => m u.w) (fun u => u.item) := item
  have hu := Scan.map hy (fun x b => (D x).view (b.saved.frame (n x)))
    (hz.saved.trace.pick ht.capture (fun u => hlt u.w))
  have hf : HasView e D (fun x => (Parcel.empty (D x).Label).frame (n x)) := by
    have ho := Runs.const (e := e) (meterKey none)
    have h₁ := HasSet.empty (a := fun x => (D x).mark) (e := e)
    have h₂ := HasSet.empty (a := fun x => (D x).actor) (e := e)
    exact ht.pair (ho.pair (ho.pair (ho.pair ((Runs.const (0:ℚ)).pair (h₁.pair h₂)))))
  apply (hu.headD hf).congr
  intro x
  dsimp only [y]
  rw [← first_frame]
  cases (E x).filter (fun b => decide (n x < startTime b.dst)) <;> rfl

theorem HasSweepSteps.entry (h : HasSweepSteps e D m E) (hi : HasJob e D i) :
    Runs e (fun x => (decide (i x ∈ (bundle (E x)).answer.tasks),
      (bundle (E x)).answer.addr (i x))) := by
  let a := fun x => (D x).tile (m x)
  let c := read E e a
  have hc : HasSweepStep c (fun u => D u.w) (fun u => m u.w) (fun u => u.item) := item
  let y := fun x => (E x).filter (fun b => decide (i x ∈ b.saved.answer.tasks))
  have hy : HasSweepSteps e D m y := Scan.filter h (fun x b => decide (i x ∈ b.saved.answer.tasks))
    (hc.saved.output.mark hi.capture)
  have hz : HasSweepStep (read y e a) (fun u => D u.w) (fun u => m u.w) (fun u => u.item) := item
  have hu := Scan.map hy (fun x b => (true,b.saved.answer.addr (i x)))
    ((Runs.const true).pair (hz.saved.output.addr hi.capture))
  exact (hu.headD (.const (false,0))).congr (fun x => first_answer (D x) (E x) (i x))

theorem HasSweepSteps.bundleRun (h : HasSweepSteps e D m E)
    (hd : HasInput e D) (hm : Runs e m) :
    HasParcel e D m (fun x => Scene.bundle (E x)) := by
  have ht := hm.columns (fun x t => (D x).view ((Scene.bundle (E x)).frame t.val))
    (HasSweepSteps.frame h.capture (Runs.item _ _ _) (fun u => u.item.isLt))
  have ha := hd.tab (fun x i => (decide (i ∈ (Scene.bundle (E x)).answer.tasks),
    (Scene.bundle (E x)).answer.addr i))
    (HasSweepSteps.entry h.capture HasJobs.item)
  have hs := Scan.map h (fun _ b => b.saved.credit) item.saved.credit
  exact ht.pair (ha.pair (hs.sum.congr fun x => credit_sum (E x)))

end SAP.Runtime
