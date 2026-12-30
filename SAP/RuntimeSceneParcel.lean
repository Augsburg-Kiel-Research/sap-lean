/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeScenePanel
public import SAP.CellsTimeVerify

@[expose] public section

/-! # Encoding the table witness and testing its lifted trace -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


open Finset
variable {q : ∀ x, ℕ → Scene.Frame (D x).Label}
    {P B : ∀ x, Scene.Fence (D x).Label} {v w : Ω → ℚ} {g : Ω → ℤ}
    {l u n : Ω → ℕ}

variable {F G : ∀ x, Parcel (D x).Label} {r : ∀ x, Region (D x).Label}
    {s : ∀ x, Answer (D x).Label}


abbrev ParcelCode := List Source.ViewCode × Output × ℚ

def Source.parcel (D : Source) (m : ℕ) (Q : Parcel D.Label) : ParcelCode :=
  (List.ofFn (fun t : Fin m => D.view (Q.frame t.val)), D.answer Q.answer, Q.credit)

abbrev HasParcel (e : Ω → R) (D : Ω → Source) (m : Ω → ℕ)
    (Q : ∀ x, Parcel (D x).Label) :=
  Runs e (fun x => (D x).parcel (m x) (Q x))

theorem HasParcel.trace (h : HasParcel e D m F) :
    HasHistory e D m (fun x => (F x).frame) := h.fst

theorem HasParcel.output (h : HasParcel e D m F) :
    HasAnswer e D (fun x => (F x).answer) := h.snd.fst

theorem HasParcel.credit (h : HasParcel e D m F) :
    Runs e (fun x => (F x).credit) := h.snd.snd

theorem HasParcel.liftRow (h : HasParcel e D m F) (hm : Runs e m)
    (hp : HasFence e D P) (hb : HasFence e D B) (hv : Runs e v) :
    HasParcel e D m (fun x => Scene.liftRow (D x).X (v x) (P x) (B x) (F x)) :=
  (h.trace.restore hm hp hb hv).pair h.snd

theorem HasParcel.add (h : HasParcel e D m F) (hs : HasAnswer e D s) (hd : HasInput e D) :
    HasParcel e D m (fun x => (F x).add (D x).X (s x)) :=
  h.fst.pair ((h.output.combine hs hd).pair (h.credit.add (hs.value hd)))

theorem HasParcel.join (h : HasParcel e D m F) (k : HasParcel e D m G) (hn : Runs e n)
    (hd : HasInput e D) (hm : Runs e m) :
    HasParcel e D m (fun x => (F x).join (n x) (G x)) := by
  let c := read (fun x => List.finRange (m x)) e (fun _ i => i.val)
  have hc : HasParcel c (fun u => D u.w) (fun u => m u.w) (fun u => F u.w) := h.capture
  have kc : HasParcel c (fun u => D u.w) (fun u => m u.w) (fun u => G u.w) := k.capture
  have hi : Runs c (fun u => u.item.val) := Runs.item _ _ _
  refine Runs.pair (hm.columns (fun x (t : Fin (m x)) => (D x).view
    (((F x).join (n x) (G x)).frame t.val)) ?_)
    ((h.output.combine k.output hd).pair (h.credit.add k.credit))
  exact Runs.embIf (e := c) (fun u => (D u.w).view) (hi.ltN hn.capture)
    (hc.trace.pick hi (fun u => u.item.isLt)) (kc.trace.pick hi (fun u => u.item.isLt))

theorem HasScene.gapPass (h : HasScene e D J) (hr : HasArea e D r)
    (hv : Runs e v) (hw : Runs e w) (hl : ∀ x, (r x).l < (r x).v) (hu : ∀ x, (r x).v ≤ m x) :
    Runs e (fun x => decide (Scene.gapPass (J x) (v x) (w x)
      (r x).l (r x).v (r x).P (r x).B)) :=
  (hr.l.ltN hr.v).conj (h.panel (h.blanks hr.P hr.B hr.l hr.v) hr.P hr.B hr.l
    (hr.v.subN (.const 1)) hv hw (fun x => by have := hl x; omega)
    (fun x => by have := hl x; have := hu x; omega))

theorem HasScene.passes (h : HasScene e D J) (hr : HasArea e D r)
    (hv : Runs e v) (hg : Runs e g) (hf : HasParcel e D m F)
    (hl : ∀ x, (r x).l < (r x).v) (hu : ∀ x, (r x).v ≤ m x) :
    Runs e (fun x => decide (Scene.passes (J x) (v x) (g x)
      (r x).l (r x).v (r x).P (r x).B (F x))) := by
  let a := fun x => Scene.cutoff (J x).a (g x+1)
  let G := fun x => Scene.liftRow (D x).X (a x) (r x).P (r x).B (F x)
  have ha := h.shift.cutoff (hg.addZ (.const 1))
  have hk := hf.liftRow h.times hr.P hr.B ha
  have hw := h.shift.sceneLevel (hg.addZ (.const 1))
  refine Runs.conj (hr.l.ltN hr.v) ?_
  refine Runs.conj (h.panel hk.trace hr.P hr.B hr.l (hr.v.subN (.const 1)) hv hw
    (fun x => by have := hl x; omega) (fun x => by have := hl x; have := hu x; omega)) ?_
  let c := setRead (fun x => Ico (r x).l (r x).v) e (fun _ => Function.Embedding.refl ℕ)
  have hc : HasParcel c (fun u => D u.w) (fun u => m u.w) (fun u => F u.w) := hf.capture
  have kc : HasParcel c (fun u => D u.w) (fun u => m u.w) (fun u => G u.w) := hk.capture
  have ht : Runs c (fun u => u.item) := HasSet.item
  have H (t : Cursor (fun x => ordered (Function.Embedding.refl ℕ) (Ico (r x).l (r x).v))) :
      t.item < m t.w :=
    (mem_Ico.mp ((mem_ordered _ _ _).mp t.mem)).2.trans_le (hu _)
  apply (hr.l.halfOpen hr.v).forallMem
  exact Runs.embEq (e := c) (fun t => (D t.w).view) ((kc.trace.pick ht H).visible ha.capture)
    (hc.trace.pick ht H)

end SAP.Runtime
