/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepIndex

@[expose] public section

/-! An optimized row has valid frame cuts and all its claimed profit is realizable. It improves every comparison chain even when that chain uses independently optimized children. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ}
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}

variable {E es : List (Step ι m)} {e : Step ι m}


variable [LinearOrder ι] [Fintype ι]

def chooseRow (D : Job X m) (g : ℤ) (p b : Vertex ι) (E : List (Step ι m)) :=
  let C := catalog D g p b E
  (C.select D.T D.hc).map fun y => (bundle (C.steps y.choices)).add X y.placed

theorem chooseRow_spec (hok : ∀ e ∈ E, StepOK D (cutoff D.a g) (level D.a g) g e)
    (hl : startTime p < startTime b) :
    (∀ F ∈ chooseRow D g p b E, GoodRow D (cutoff D.a g) (level D.a g) g p b F) ∧
    ∀ (L : Scene ι) w, Sample D.T D.R D.M L w → L.a = D.side →
      p.1 = L.gate D.T D.R w (cutoff D.a g) (startTime p) →
      b.1 = L.gate D.T D.R w (cutoff D.a g) (startTime b) →
      L.High D.T D.R (startTime p) (startTime b-1) (level D.a g) →
      ∀ es, Tour E p b es → (∀ e ∈ es, Emits D g L e) →
      ∀ x, Fractional X (Palette.board D.T D.R D.a g).width accuracy x →
      (∀ i c, 0 < x i c → inside D.T (startTime p) (startTime b-1) i ∧
        L.Permit X D.a g i (Palette.index D.R D.a g c).val) →
      ∃ F ∈ chooseRow D g p b E, (bundle es).credit + (1-11*accuracy)*fractionalValue X x ≤ F.credit := by
  let C := catalog D g p b E
  obtain ⟨hv,hs⟩ := C.select_spec D.T D.hr D.hc
  constructor
  · intro F hF
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hF
    have hh := hv _ hy
    have ht := C.toTour hh.path.sequence
    have hh' := ht.row hok
    refine ⟨hh'.cart,?_⟩
    intro L w hf
    have hf' : FitsRow D (cutoff D.a g) (startTime p) (startTime b)
        (bundle (C.steps y.choices)) L w := ⟨hf.sample,hf.side,hf.agree⟩
    obtain ⟨hp,hb,hhg⟩ := hh'.gates hl hf'
    obtain ⟨h₁,h₂⟩ := hh'.sound L w hf'
    obtain ⟨h₃,h₄⟩ := hh.output L (ht.represented hok hl hf.sample hf.side hp hb hhg
      (ht.reports hok rfl hf') y.choices rfl)
    obtain ⟨hc,he⟩ := h₁.promote D.hc.le h₃ (by
      intro i hi
      have hh := (C.inside_iff D.T).mp (h₄ i hi)
      have hu : D.T.last i ≤ startTime b - 1 := hh.2
      exact ⟨hh.1,by change D.T.last i < startTime b; omega⟩)
    refine ⟨hc,?_⟩
    change (bundle (C.steps y.choices)).credit + X.value y.placed.tasks =
      _ + X.value (concat (bundle (C.steps y.choices)).answer y.placed).tasks
    rw [he,h₂,add_assoc]
    rfl
  intro L w h ha hp hb hg es ht hr x hx ht'
  obtain ⟨is,hi,he⟩ := ht.path hok hl
  obtain ⟨y,hy,hy'⟩ := hs L _ hi (ht.represented hok hl h ha hp hb hg hr is he) x hx
    (fun i c hi' => ⟨(C.inside_iff D.T).mpr (ht' _ _ hi').1,(ht' _ _ hi').2⟩)
  refine ⟨_,Option.map_eq_some_iff.mpr ⟨y,hy,rfl⟩,?_⟩
  have ha' := C.prices hok hi
  rw [he] at ha'
  change _ ≤ (bundle (C.steps y.choices)).credit + X.value y.placed.tasks
  rw [ha',C.prices hok (hv y hy).path]
  exact hy'

end Scene
end SAP.Quantitative.Saturation
