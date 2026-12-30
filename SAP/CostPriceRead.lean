/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPriceItems

@[expose] public section

/-! A bundle position is read directly from its first or last cell. Other positions are DSA outputs. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
open Quantitative Quantitative.Price
open Quantitative.Price.Layer (size)
variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {i : ∀ x, (D x).Label} {p r : Ω → ℚ} {t : ℕ}
    {l u : Ω → ℕ} {H : ∀ x, Tiny.Layer.Table (D x).Label}

variable {a : Ω → Bundle t} {b : ∀ x, Layer.Output (D x).Label t}

theorem HasReservation.addr (h : HasReservation e a) (hd : HasInput e D) (hp : Runs e p) :
    Runs e (fun x => if (a x).1 then (D x).X.capacity - stop (p x) (a x).2.2
      else start (p x) (a x).2.1) :=
  h.fst.test.branch (hd.capacity.sub (h.last hp)) (h.first hp)

theorem HasInput.priceRead (hd : HasInput e D) (hp : Runs e p)
    (hi : HasJob e D i) (ha : HasAnswer e D (fun x => ⟨assigned (b x).cell,(b x).addr⟩))
    (hb : HasMaybe e (fun _ => reservation t) (fun x => (b x).bundle (i x))) :
    Runs e (fun x => Layer.addr (p x) (D x).X (b x) (i x)) := by
  let d := read (fun x => ((b x).bundle (i x)).toList) e (fun _ => reservation t)
  have hc : HasInput d (fun u => D u.w) := hd.capture
  have hh : HasReservation d (fun u => u.item) := Runs.item _ _ _
  apply (hb.elim (ha.addr hi) (fun x a => if a.1 then
    (D x).X.capacity - stop (p x) a.2.2 else start (p x) a.2.1) (hh.addr hc hp.capture)).congr
  intro x
  simp only [Layer.addr]
  cases (b x).bundle (i x) <;> rfl

theorem HasInput.pricePacking (hd : HasInput e D) (hp : Runs e p)
    (ha : HasAnswer e D (fun x => ⟨assigned (b x).cell,(b x).addr⟩))
    (hb : HasTab e D (fun x i => singletonKey (reservation t) ((b x).bundle i))) :
    HasAnswer e D (fun x => ⟨Layer.occupied (b x),Layer.addr (p x) (D x).X (b x)⟩) := by
  let d := read (fun x => (D x).ids) e (fun x => (D x).job)
  have hc : HasInput d (fun u => D u.w) := hd.capture
  have hi : HasJob d (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hv : HasAnswer d (fun u => D u.w)
      (fun u => ⟨assigned (b u.w).cell,(b u.w).addr⟩) := ha.capture
  have ht : HasTab d (fun u => D u.w)
      (fun u i => singletonKey (reservation t) ((b u.w).bundle i)) := hb.capture
  have hh : HasMaybe d (fun _ => reservation t) (fun u => (b u.w).bundle u.item) := ht.apply hi
  unfold HasAnswer Source.answer
  apply hd.tab
  apply Runs.pair
  · apply (((Scan.count hh).equal (.const 0)).negBool.or (hv.mark hi)).congr
    intro u
    apply Bool.eq_iff_iff.mpr
    simp [Layer.occupied,Cells.assigned]
    cases (b u.w).bundle u.item <;> simp
  · exact hc.priceRead (b := fun u => b u.w) hp.capture hi hv hh

end SAP.Runtime
