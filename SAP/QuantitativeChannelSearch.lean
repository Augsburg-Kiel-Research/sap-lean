/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelRegular

@[expose] public section

/-!
# From a search in one zone to a sound time-tile menu
-/
namespace SAP.Quantitative.Trim.Scene
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι]
    (A : Scene ι) (X : Instance ι) (all : Finset ι)

abbrev Search (ι : Type) := Scene ι → Mark ι → Mark ι → List (Piece ι (Route ι))

def run (f : Search ι) :=
  ((A.D X all).surround (-A.margin X all) (A.left.extent X) (A.margin X all)
    (A.start X all) (A.finish X all) (f A)).map (A.output X)

def menu (f : Search ι) :=
  ((guesses X all).flatMap (fun A => A.run X all f)).filter (fun t => decide (Sound X t))

theorem menu_sound (f : Search ι) : ∀ t ∈ menu X all f, Sound X t :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

structure Offered (a : Answer ι) (s : Finset ι) (b c : Mark ι) (x : Route ι) : Prop where
  rows : Flush X a
  interval : Regular (A.D X all) (A.test X all) 0 (A.left.extent X) b c
  limits : Exact (A.D X all) (A.test X all) 0 (A.left.extent X) b c x s
    (Zone.base X a A.p A.q A.d) (fun i => Zone.reach X a A.p A.q i A.d)
  offer : Offer (A.D X all) X (A.test X all) (Zone.values X A.p A.q A.d) (A.left.extent X)
    b c x s (Zone.base X a A.p A.q A.d) (fun i => Zone.reach X a A.p A.q i A.d)

variable {A X all} {a : Answer ι} {w : Route ι} {s : Finset ι} {f : Search ι} {P : ℚ}

theorem extend (hg : A ∈ guesses X all) (hc : A.Correct X) (h : A.Complete X all w)
    (hs : (A.D X all).short w) (hm : ∀ e ∈ line w, faithful X a e) (ha : Flush X a)
    (ho' : observes X a A.l.1 A.r.1 (line w)) (ht : ∀ i ∈ s, A.relevant X all i)
    (hf : ∀ b c x, A.Offered X all a s b c x → ∃ y ∈ f A b c,
      (A.D X all).Pack X (A.test X all) 0 (A.left.extent X) b c y ∧
      (A.D X all).pay x + P ≤ (A.D X all).score X y) :
    ∃ t ∈ menu X all f, (course X).src t = A.l ∧ (course X).dst t = A.r ∧
      (A.D X all).pay w + P ≤ Tile.pay X t := by
  obtain ⟨hp,ho,hq,_⟩ := hc.left
  have hw := (margin_ge A X all).1
  have hl := neg_nonpos.mpr (X.cap_pos.le.trans hw)
  have hu : 0 ≤ A.left.extent X := by
    change 0 ≤ Zone.extent X A.p A.q A.d
    change 0 ≤ A.p at hp
    change A.p ≤ A.q at ho
    change A.q ≤ X.capacity at hq
    cases A.d <;> simp only [Zone.extent] <;> linarith only [hp,ho,hq]
  have hr : A.left.extent X ≤ A.margin X all :=
    (Zone.size hp ho hq).trans hw
  obtain ⟨y,hy,hv,hp'⟩ := Survey.surround_bound (X := X) (test := A.test X all)
    (f := f A) (P := P) h hs hl hu hr (by
      rintro b c x hx hs' ⟨_,hb⟩ ⟨_,hc'⟩ hread
      have hh : Exact (A.D X all) (A.test X all) 0 (A.left.extent X) b c x s
          (Zone.base X a A.p A.q A.d) (fun i => Zone.reach X a A.p A.q i A.d) := by
        intro i hi z hl hr hz
        unfold Survey.passes at hz
        rw [← hread z hl hr] at hz
        exact h.tight hc ho' i hi z hl hr hz
      refine hf b c x ⟨ha,hc.regular.restrict hb hc' hl hr,hh,hx,hs',fun i _ =>
        ⟨Zone.near_le,Zone.release_mem ha hp ho hq⟩,fun i _ => Zone.reach_le,?_⟩
      intro i hi z hz hz'
      have hl' := Zone.near_le.trans hz
      have hr' := hz'.trans Zone.reach_le
      rw [Survey.passes,← hread z hl' hr']
      apply (h.point hc).mpr
      obtain ⟨h₁,h₂⟩ := Zone.window hz hz'
      exact ⟨ht i hi,hl',hr',fun e he h => hm _ he i h _ h₁ h₂⟩)
  obtain ⟨hs',hl',hr',he⟩ := Valid.output hv hc
  exact ⟨A.output X y,List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨A,hg,List.mem_map.mpr ⟨_,hy,rfl⟩⟩,decide_eq_true hs'⟩,hl',hr',hp'.trans_eq he.symm⟩

end SAP.Quantitative.Trim.Scene
