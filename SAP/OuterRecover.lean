/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterWalls

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

def solve {X : Instance ι} (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))
    (far : Bool) (k b d cap : ℕ) :=
  (Pane.menu (pool L far) (label L tag far) k ((d+1)*b) cap d).solve
    (data X) (Pane.frame (pool L far))

theorem valid {X : Instance ι} (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))
    (far : Bool) (k b d cap : ℕ) :
    X.Valid (solve L tag far k b d cap) := Menu.valid _ _ _

open scoped Classical in
include D in
theorem Rules.recover (tag : ι ↪ Fin (Fintype.card ι)) {k b d cap : ℕ} {γ : ℚ}
    (hd : 0 < P.d) (hg : 0 ≤ γ) (dis : Dissections k b d (γ/4))
    (hc : 1+((d+1)*b)*(rate P.X.capacity P.d P.τ + limit) ≤ cap) :
    (1-γ)*(both s).sum (data P.X).weight ≤ P.X.value (solve L tag far k b d cap).tasks := by
  refine Pane.recover (data P.X) (pool L far) (label L tag far)
    (win (label L tag far) ordinate) key (pay (book P s far)) (both s) hg dis
    D.legal (fun _ => D.listed) (separated tag far D.clock) injective
    (fun _ _ => rfl) (fun i _ => self _ i) (fun i _ => few _ i) (D.unique tag)
    (le_trans (Nat.le_add_right _ _) hc) ?_
  intro J _ ws hw safe u hu touch
  exact (D.walls hd ws safe u hu touch).trans
    ((Nat.mul_le_mul_right _ hw).trans ((Nat.le_add_left _ _).trans hc))

end SAP.Outer
