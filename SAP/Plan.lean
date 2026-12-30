/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Walls
public import SAP.Third

@[expose] public section

/-! A planar dissection supplies only incidence information. Its boundary
width in tasks is a consequence of the isolated segments. -/
namespace SAP.Contact.Drawing
open Dissection Finset
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))

def Separate (p q : Place X) :=
  ∀ (hp : p ∈ L) (hq : q ∈ L) x y, Shape tag hp x y → ¬Shape tag hq x y

structure Split (p : Disk (Place X)) (ps : Finset (Disk (Place X))) : Prop where
  inside : ∀ b ∈ ps, b.inside ⊆ p.inside
  full : ∀ b ∈ ps, ∀ i ∈ b.inside, i ∈ L
  outside : ∀ b ∈ ps, ∀ i ∈ b.inside, ∀ j ∈ L, j ∉ b.inside → j ∉ b.boundary →
    Separate L tag j i
  apart : ∀ b ∈ ps, ∀ c ∈ ps, b ≠ c → ∀ i ∈ b.inside, ∀ j ∈ c.inside,
    i ≠ j ∧ Separate L tag i j

variable (M : Menu (Place X)) (iso : Finset (Bands.Segment (Place X))) (B : ℕ)

inductive Plan : Disk (Place X) → Prop where
  | node (p : Disk (Place X)) (ps : Finset (Disk (Place X))) (ws : List Wall)
      (disk : p ∈ M.disks)
      (degree : ps.card ≤ M.degree)
      (complexity : ws.length ≤ B)
      (safe : ∀ w ∈ ws, wallSafe L tag iso w)
      (boundary : ∀ i ∈ p.boundary, ∃ w ∈ ws, hits L tag w i)
      (step : Split L tag p ps)
      (cut : (∀ i ∈ p.inside, i ∉ ps.biUnion Disk.inside → ∃ w ∈ ws, hits L tag w i) ∨
        (∀ i ∈ p.inside, ∀ j ∈ p.inside, Sum.inl i ∈ iso → Sum.inl j ∈ iso → i = j))
      (children : ∀ b ∈ ps, Plan b) : Plan p

variable {P : Classes ι} {t : Finset (Place P.X)} {S G : List ℚ} {ids : List ι}
    {M : Menu (Place P.X)} {tag} {B} {iso : Finset (Bands.Segment (Place P.X))}
    {p : Disk (Place P.X)}

theorem Plan.tree (D : Layout P t (candidates P.X ids S G)) (hd : 0 < P.d)
    (hc : 1 + B * rate P.X.capacity P.d P.τ ≤ M.cap)
    (plan : Plan (candidates P.X ids S G) tag M iso B p) :
    M.Tree (data P.X).ok (Payments.keep t (bands P t).pay iso) p := by
  let L := candidates P.X ids S G
  let s := Payments.keep t (bands P t).pay iso
  have st : s ⊆ t := filter_subset _ _
  have isolated (i) (hi : i ∈ s) := (mem_filter.mp hi).2
  have sep {i j : Place P.X} (hi : i ∈ L) (hj : j ∈ L) (h : Separate L tag i j) :
      (data P.X).ok i j := by
    by_contra hn
    obtain ⟨x,y,hx,hy⟩ := crosses tag hi hj (starts hi) (starts hj) hn
    exact h hi hj x y hx hy
  induction plan with
  | node p ps ws disk degree complexity safe boundary step cut children ih =>
    have bound (u : Finset (Place P.X)) (hu : u ⊆ s)
        (touch : ∀ i ∈ u, ∃ w ∈ ws, hits L tag w i) : u.card ≤ M.cap := by
      have h := (D.walls hd (hu.trans st) (fun i hi => isolated _ (hu hi)) ws safe touch).trans
        (Nat.mul_le_mul_right _ complexity)
      omega
    refine Menu.Tree.node p ps disk degree ?_ ?_ step.inside ?_ ?_ ih
    · exact bound _ inter_subset_left (fun i hi => boundary i (mem_inter.mp hi).2)
    · let u := Menu.pending s p ps
      have sub (i) (hi : i ∈ u) := mem_inter.mp (mem_sdiff.mp hi).1
      rcases cut with step|leaf
      · exact bound u (fun i hi => (sub i hi).1)
          (fun i hi => step i (sub i hi).2 (mem_sdiff.mp hi).2)
      · have hu : u.card ≤ 1 := card_le_one.mpr (fun i hi j hj =>
          leaf i (sub i hi).2 j (sub j hj).2
            (isolated i (sub i hi).1 (bar_mem _ _)) (isolated j (sub j hj).1 (bar_mem _ _)))
        exact hu.trans (by omega)
    · intro b hb i hi j hj hn ht
      exact sep (D.member j (st hj)) (step.full _ hb i hi)
        (step.outside b hb i hi j (D.member j (st hj)) hn ht)
    · intro b hb c hc' ne i hi j hj
      obtain ⟨h,h'⟩ := step.apart b hb c hc' ne i hi j hj
      exact ⟨h,sep (step.full _ hb i hi) (step.full _ hc' j hj) h'⟩

end SAP.Contact.Drawing
