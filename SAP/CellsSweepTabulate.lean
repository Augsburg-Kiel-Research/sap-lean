/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepChain

@[expose] public section

/-! For each interval and signature pair solve two end flags. The result can be used as a single transition at the immediately lower rank. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


variable {pay : ℤ → ι → ℚ} {rs : List (Record ι)}

def storeRow (D : Job X m) (g : ℤ) (E : List (Step ι m)) (J : Region ι) (flag : Bool) :=
  (chooseRow D g J.src (J.dst flag) E).map (Record.mk J flag)

def tabulate (D : Job X m) (g : ℤ) (rs : List (Record ι)) : List (Record ι) :=
  let x := cutoff D.a g
  let y := level D.a g
  let E := tiles D x y g rs
  (D.regions x ×ˢ [false,true]).filterMap fun z => storeRow D g E z.1 z.2

theorem tabulate_ok (h : TableOK D (g+1) rs) : TableOK D g (tabulate D g rs) := by
  intro r hr
  obtain ⟨⟨J,f⟩,hj,he⟩ := List.mem_filterMap.mp hr
  obtain ⟨F,hF,rfl⟩ := Option.map_eq_some_iff.mp he
  have hh : J.l < J.v := (Job.region_iff.mp (List.mem_product.mp hj).1).1
  exact (chooseRow_spec (tiles_ok (upperScale _ _).proper h)
    (p := J.src) (b := J.dst f) hh).1 F hF

namespace Comparison
variable (h : Comparison D L w pay)
include h

theorem tabulate_covers (hr : CoversRow D L w pay (g+1) rs) :
    CoversRow D L w pay g (tabulate D g rs) := by
  refine ⟨tabulate_ok hr.ok,?_⟩
  intro l v hj hh
  let J := spanKey D L w (cutoff D.a g) l v
  obtain ⟨hl,hu,hp,hb⟩ := Job.region_iff.mp hj
  change l < v at hl
  change v ≤ m at hu
  obtain ⟨out,es,ht,he,hc⟩ := h.chain hr (upperScale D g) hu hb hl.le hp
    (fun t ha hb => hh _ ha (Nat.le_sub_one_of_lt hb)) (flag := false)
    (fun h => False.elim (Bool.false_ne_true h))
  have hok := tiles_ok (upperScale D g).proper hr.ok
  obtain ⟨x,hx,ha,hv⟩ := h.fraction g l v hl hu
  obtain ⟨F,hF,hs⟩ := (chooseRow_spec hok (p := J.src) (b := J.dst out) hl).2 L w
    h.sample h.side rfl rfl hh es ht (he rfl) x hx ha
  refine ⟨⟨J,out,F⟩,List.mem_filterMap.mpr ⟨(J,out),List.mem_product.mpr ⟨hj,by cases out <;> simp⟩,
    Option.map_eq_some_iff.mpr ⟨_,hF,rfl⟩⟩,rfl,?_⟩
  rw [bundle_credit hok ht] at hs
  unfold due at hc ⊢
  change _ ≤ F.credit
  linarith only [hv,hc,hs]

end Comparison

end Scene
end SAP.Quantitative.Saturation
