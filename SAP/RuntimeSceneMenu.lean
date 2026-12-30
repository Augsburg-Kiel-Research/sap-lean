/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeScene

@[expose] public section

/-! # Explicit rational menus of the tall and floor records -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}

variable {s v : Ω → ℚ} {n : Ω → ℕ} {i : ∀ x, (D x).Label}

theorem Runs.gridStep (h : Runs e s) (k : Runs e n) :
    Runs e (fun x => Quantitative.Saturation.step (s x) (n x)) :=
  (k.cast.add (.const 2)).mul (h.div (.const (2^154)))

theorem Runs.gridSplit (h : Runs e s) (k : Runs e n) :
    Runs e (fun x => Quantitative.Saturation.split (s x) (n x)) :=
  (h.div (.const (2^96))).max (((Runs.const (1-1/2^154)).mul h).min
    (k.cast.mul (h.div (.const (2^250)))))

private theorem smallGrid (e : Ω → R) (n : ℕ) :
    HasSet e (fun _ => Function.Embedding.refl ℕ) (fun _ => Finset.range n) :=
  .const _

theorem Runs.floorCodes (h : Runs e s) (k : Runs e v) :
    HasSet e (fun _ => floorKey) (fun x => Scene.floorCodes (s x) (v x)) := by
  apply (smallGrid e (2^154+1)).image
  exact (k.capture.gridStep HasSet.item).pair
    (((Runs.const (1+1/2^146/2)).mul h.capture).pair k.capture)

theorem Runs.tallCodes (h : Runs e s) (k : Runs e v) :
    HasSet e (fun _ => tallKey) (fun x => Scene.tallCodes (s x) (v x)) := by
  unfold Scene.tallCodes
  apply HasSet.insert
  · apply HasSet.union
    · apply (smallGrid e (2^154+1)).image
      exact (h.capture.sub (k.capture.gridStep HasSet.item)).pair (h.capture.pair k.capture)
    apply (smallGrid e (2^250+1)).image
    exact (h.capture.gridSplit HasSet.item).pair
      ((h.capture.gridSplit HasSet.item).pair k.capture)
  exact (h.div (.const (2^96))).pair ((h.div (.const (2^96))).pair k)

theorem HasScene.scalars (h : HasScene e D J) :
    Low.Rationals e (fun x => Scene.scalars (D x).X (J x).R) := by
  apply (Scan.toSet (a := fun _ => Function.Embedding.refl ℚ)
    (h.data.slacks h.radius).records).congr
  intro x
  dsimp only
  rw [slackList_set]

theorem HasScene.lifts (h : HasScene e D J) :
    Low.Rationals e (fun x => Quantitative.Owner.lifts (D x).X (J x).R) := by
  unfold Quantitative.Owner.lifts Quantitative.Owner.targets
  apply HasSet.image (a := fun _ => Function.Embedding.refl ℚ)
  · apply h.scalars.union
    apply h.scalars.image
    exact (Runs.const 24).mul HasSet.item
  exact (Runs.const (92/100)).mul HasSet.item

theorem HasScene.tallSet (h : HasScene e D J) (hi : HasJob e D i) :
    HasSet e (fun _ => tallKey) (fun x => (J x).M.tall (i x)) := by
  rcases h.menu with hm | ⟨d,hm⟩
  case inr =>
    simp only [hm, Quantitative.Owner.menu]
    apply h.scalars.biUnion
    have hs := (h.data.capacity.sub hi.height).capture (l := fun x =>
      ordered (Function.Embedding.refl ℚ) (Scene.scalars (D x).X (J x).R))
      (a := fun _ v => v)
    apply HasSet.insert
    · apply HasSet.image (a := fun _ => Function.Embedding.refl ℚ)
      · apply HasSet.insert h.lifts.capture
        exact ((Runs.const d).mul HasSet.item).min
          (((Runs.const Quantitative.Owner.κ).mul hs).div (.const 3))
      exact (hs.capture.sub HasSet.item).pair (hs.capture.pair HasSet.item.capture)
    exact ((Runs.const d).mul hs).pair (hs.pair HasSet.item)
  apply HasSet.biUnion h.scalars (b := fun _ => tallKey)
    (fun x => Scene.tallCodes (Scene.r (D x).X (i x))) ?_ |>.congr
  · intro x
    dsimp only
    rw [hm]
    rfl
  exact (h.data.capacity.sub hi.height).capture.tallCodes HasSet.item

theorem HasScene.tallList (h : HasScene e D J) (hi : HasJob e D i) :
    Scan e (fun x => (J x).tallList (i x)) (fun _ => tallKey) := by
  apply HasSet.triples Tall.main Tall.band Tall.v Tall.mk tallKey (fun _ => rfl) (fun _ _ _ => rfl)
  exact h.tallSet hi

theorem HasScene.floorSet (h : HasScene e D J) (hi : HasJob e D i) :
    HasSet e (fun _ => floorKey) (fun x => (J x).M.floor (i x)) := by
  rcases h.menu with hm | ⟨d,hm⟩
  case inr =>
    simp only [hm, Quantitative.Owner.menu]
    apply h.scalars.biUnion
    apply HasSet.image (a := fun _ => Function.Embedding.refl ℚ)
    · apply HasSet.insert h.lifts.capture
      exact (Runs.const d).mul HasSet.item
    exact HasSet.item.pair (((Runs.const (1+1/2^38)).mul hi.height.capture.capture).pair
      HasSet.item.capture)
  apply HasSet.biUnion h.scalars (b := fun _ => floorKey)
    (fun x => Scene.floorCodes ((D x).X.height (i x))) ?_ |>.congr
  · intro x
    dsimp only
    rw [hm]
    rfl
  exact hi.height.capture.floorCodes HasSet.item

theorem HasScene.floorList (h : HasScene e D J) (hi : HasJob e D i) :
    Scan e (fun x => (J x).floorList (i x)) (fun _ => floorKey) := by
  apply HasSet.triples Floor.bottom Floor.edge Floor.u Floor.mk floorKey (fun _ => rfl) (fun _ _ _ => rfl)
  exact h.floorSet hi

end SAP.Runtime
