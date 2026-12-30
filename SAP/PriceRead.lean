/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceTicket

@[expose] public section

namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Position.Layer (Mark coord)
open Tiny.Layer (Table)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {r p : ℚ} {t l u : ℕ} {H : Table ι}

abbrev Output (ι : Type) (t : ℕ) :=
  Bundles.Result ι (Bundle t) (Mark ι) (size t)

def addr (p : ℚ) (X : Instance ι) (b : Output ι t) (i : ι) : ℚ :=
  match b.bundle i with
  | none => b.addr i
  | some v => if v.1 then X.capacity-stop p v.2.2 else start p v.2.1

variable {b : Output ι t} [DecidableEq ι] [Fintype ι]

abbrev OK (T : Schedule X m) (r p : ℚ) (t l u : ℕ) (H : Table ι) (b : Output ι t) :=
  (program T r p t l u H).JointValid (board T p t) (bundles p t X) b

variable (h : OK T r p t l u H b) {i j : ι} {v w : Bundle t} {c : Fin (size t)}

omit [DecidableEq ι] in
include h in
theorem bundle_ticket (hp : 0 < p) (hi : b.bundle i = some v) :
    Ticket T r p t l u H b.route i (addr p X b i) v := by
  have hh := (choice p t X i v).mp (h.exactFit.menu i _ hi)
  obtain ⟨c,hc⟩ := (index t).surjective (v.1,v.2.2)
  refine ⟨?_,?_,c,hc,h.exactFit.allow i c ?_⟩
  · rw [coord,addr,hi]
    cases he : v.1 <;> simp [he]; linarith
  · rw [coord,addr,hi]
    cases he : v.1 <;> simp [he]; linarith
  · rw [Bundles.takes,hi]
    change decide (uses p v (index t c)) = true
    rw [hc]
    exact decide_eq_true ⟨rfl,sub_pos.mp ((X.pos i).trans_le hh),forward hp _⟩

omit [DecidableEq ι] in
include h in
theorem cell_ticket (hi : b.cell i = some c) :
    let q := index t c
    Ticket T r p t l u H b.route i (addr p X b i) (q.1,q.2,q.2) := by
  obtain ⟨hp,he,_⟩ := h.permission _ _ hi
  let q := index t c
  have hb : lo p t X.capacity q ≤ b.addr i ∧ b.addr i + X.height i ≤ lo p t X.capacity q + width t p :=
    h.bounds _ _ hi
  rw [addr,he]
  refine ⟨?_,?_,c,rfl,hp⟩ <;>
    cases hf : (index t c).1 <;>
    simp only [q,lo,stop,coord,hf,Bool.false_eq_true,ite_true,ite_false] at hb ⊢ <;> linarith

omit [DecidableEq ι] in
include h in
theorem bundle_sep (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) (hne : i ≠ j) (hm : X.Meet i j)
    (hi : b.bundle i = some v) (hj : b.bundle j = some w) :
    addr p X b i + X.height i ≤ addr p X b j ∨ addr p X b j + X.height j ≤ addr p X b i := by
  have hv := bundle_ticket h hp hi
  have hw := bundle_ticket h hp hj
  apply hv.separate hw hp hr
  intro he
  by_contra! hno
  have no (c) (ht : uses p v (index t c)) (ht' : uses p w (index t c)) : False := by
    apply h.exactFit.distinct i j hne hm c
    · rw [Bundles.takes,hi]
      exact decide_eq_true ht
    · rw [Bundles.takes,hj]
      exact decide_eq_true ht'
  rcases le_total (start p v.2.1) (start p w.2.1) with ht|ht
  · obtain ⟨c,hc⟩ := (index t).surjective (w.1,w.2.1)
    apply no c <;> rw [hc]
    · exact ⟨he.symm,ht.trans_lt (forward hp _),hno.1⟩
    · exact ⟨rfl,forward hp _,show start p w.2.1 < stop p w.2.2 by
        linarith only [hw.lower,hw.upper,X.pos j]⟩
  · obtain ⟨c,hc⟩ := (index t).surjective (v.1,v.2.1)
    apply no c <;> rw [hc]
    · exact ⟨rfl,forward hp _,show start p v.2.1 < stop p v.2.2 by
        linarith only [hv.lower,hv.upper,X.pos i]⟩
    · exact ⟨he,ht.trans_lt (forward hp _),hno.2⟩

omit [DecidableEq ι] in
include h in
theorem mixed_sep (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) (hm : X.Meet i j)
    (hi : b.cell i = some c) (hj : b.bundle j = some v) :
    addr p X b i + X.height i ≤ addr p X b j ∨ addr p X b j + X.height j ≤ addr p X b i := by
  apply (cell_ticket h hi).separate (bundle_ticket h hp hj) hp hr
  intro he
  by_contra! hno
  apply (h.permission i c hi).2.2 j _ hm
  rw [Bundles.takes,hj]
  exact decide_eq_true ⟨he,hno.1,hno.2⟩

end SAP.Quantitative.Price.Layer
