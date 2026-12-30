/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeSingles

@[expose] public section

/-!
# Reduction to threshold volume when all tasks are tiny

The remaining height-graph trial needs to serve only bodies with
height below a `2^-300` fraction of their oriented far endpoint.
The empty, crossing and near-origin trials are independent of it.
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (all : Finset ι)

def Slab (f : Scene.Search ι) :=
  ∀ (A : Scene ι) a s y b c x,
  let L := Zone.base X a A.p A.q A.d
  let R := fun i => Zone.reach X a A.p A.q i A.d
  A.Offered X all a s b c x →
  Windows.InWindows X L R s y → (∀ i ∈ s, X.Active i A.t) →
  (∀ i ∈ s, ¬High X R i) →
  ∃ z ∈ f A b c, (A.D X all).Pack X (A.test X all) 0 (A.left.extent X) b c z ∧
    (A.D X all).pay x + proceeds X s R/1480 ≤ (A.D X all).score X z

def menu (f : Scene.Search ι) :=
  Time.singles X all ++ Scene.menu X all (Scene.close X all) ++ Scene.menu X all f

theorem menu_sound (f : Scene.Search ι) : ∀ t ∈ menu X all f, Sound X t := by
  intro t ht
  rcases List.mem_append.mp ht with ht|ht
  · rcases List.mem_append.mp ht with ht|ht
    · exact Time.singles_sound _ _ _ ht
    · exact Scene.menu_sound _ _ _ _ ht
  · exact Scene.menu_sound _ _ _ _ ht

variable {X all} {a : Answer ι} {l t r : ℚ} {j k : ι}
    {d : Zone} {s : Finset ι} {y : ι → ℝ} {p q : ℚ} {f : Scene.Search ι}

theorem Slab.bound (hf : Slab X all f)
    (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (ht : t ∈ ends X)
    (hx : lower X a j ≤ upper X a j) (hy : lower X a k ≤ upper X a k)
    (hj : X.Active j t) (hk : X.Active k t) (h₁ : l ≤ X.start j) (h₂ : X.stop k ≤ r)
    (hp : p = min (lower X a j) (lower X a k))
    (hq : q = max (lower X a j) (lower X a k))
    (hs : ∀ i ∈ s, i ∈ all ∧ X.Active i t ∧ X.start j ≤ X.start i ∧ X.stop i ≤ X.stop k)
    (hw : Windows.InWindows X (lower X a) (upper X a) s y)
    (hz : ∀ i ∈ s, Zone.In X a y p q d i)
    (hh : ∀ i ∈ s, ¬High X (fun i => Zone.reach X a p q i d) i) :
    ∃ b ∈ Scene.menu X all f, (course X).src b = node X a l ∧
      (course X).dst b = node X a r ∧
      X.value (born X a.tasks l r) + proceeds X s (fun i => Zone.reach X a p q i d)/1480 ≤
        Tile.pay X b := by
  subst p q
  obtain ⟨w,hg,hc,h,hn,hm,he,ho⟩ := Scene.lift ha hd hl hr ht hx hy hj hk h₁ h₂ d
  rw [← he]
  apply Scene.extend (s := s) hg hc h hn hm ha ho hs
  intro b c x ho
  have hw' := Zone.local_windows hc.left.lo hc.left.order hc.left.hi hw hz
  exact hf _ _ _ _ b c x ho hw' (fun _ hi => (hs _ hi).2.1) hh

end SAP.Quantitative.Trim
