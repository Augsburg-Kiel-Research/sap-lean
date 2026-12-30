/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepWhole

@[expose] public section

/-! Split the comparison at each ordinary slot. The unique maximal intervening run is one tile, and its right bit forces the next ordinary transition. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


variable {pay : ℤ → ι → ℚ} {rs : List (Record ι)} {J : Region ι} {flag : Bool}

theorem earnings_null (l : ℕ) : due D L w pay g l l = 0 := by
  have hh : Tiny.Layer.credit D.T (pay g) l l = 0 := by
    refine sum_eq_zero fun i _ => ite_eq_right ?_
    rintro ⟨hl,hu⟩
    exact hu.not_ge (hl.trans (D.T.length _))
  simp [due,earnings,hh]

def Chain (D : Job X m) (L : Scene ι) (w : ι → ℕ) (pay : ℤ → ι → ℚ)
    (x y : ℚ) (g : ℤ) (rs : List (Record ι)) (l v : ℕ) (flag : Bool) :=
  ∃ (out : Bool) (es : List (Step ι m)), Tour (tiles D x y g rs) (endpoint D L w x l flag)
    (endpoint D L w x v out) es ∧ (x = cutoff D.a g → ∀ e ∈ es, Emits D g L e) ∧
    due D L w pay (g+1) l v ≤ (es.map Tile.credit).sum

theorem Chain.cons {s : ℕ} {u : Bool} {e : Step ι m}
    (h : Chain D L w pay x y g rs s v u)
    (he : e ∈ tiles D x y g rs)
    (ha : e.src = endpoint D L w x l flag) (hb : e.dst = endpoint D L w x s u)
    (hh : x = cutoff D.a g → Emits D g L e)
    (hp : due D L w pay (g+1) l v ≤ e.credit + due D L w pay (g+1) s v) :
    Chain D L w pay x y g rs l v flag := by
  obtain ⟨out,es,ht,hr,hs⟩ := h
  refine ⟨out,e::es,?_,?_,?_⟩
  · rw [←ha]; exact .cons he (hb.symm ▸ ht)
  · intro hx z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hh hx
    exact hr hx _ hz
  rw [List.map_cons,List.sum_cons]
  exact hp.trans (add_le_add_right hs _)

namespace Comparison
variable (h : Comparison D L w pay)
include h

theorem chain (hr : CoversRow D L w pay (g+1) rs) (ha : Scale D x y g)
    (hu : v ≤ m) (hb : L.gate D.T D.R w x v ∈ D.boundary x)
    (hl : l ≤ v) (hp : L.gate D.T D.R w x l ∈ D.boundary x)
    (hh : ∀ t, l ≤ t → t < v → y ≤ L.slack D.T D.R t)
    (hf : flag → l < v → L.Ordinary D.T D.R (level D.a (g+1)) l) :
    Chain D L w pay x y g rs l v flag := by
  generalize he : v - l = n
  induction n using Nat.strong_induction_on generalizing l flag with
  | ind n ih' =>
    rcases hl.eq_or_lt with he'|hl
    · subst l
      exact ⟨flag,[],.nil _,by simp,by simp [earnings_null]⟩
    have ih (s) (hs : s ≤ v) (hg : L.gate D.T D.R w x s ∈ D.boundary x)
        (hh : ∀ t, s ≤ t → t < v → y ≤ L.slack D.T D.R t) {flag : Bool}
        (hf : flag → s < v → L.Ordinary D.T D.R (level D.a (g+1)) s) (h' : l < s) :=
      ih' (v-s) (by omega) hs hg hh hf rfl
    have ht := hl.trans_le hu
    by_cases ho : L.Ordinary D.T D.R (level D.a (g+1)) l
    · let f := L.projection D.T D.R w x l
      obtain ⟨hm,hv,he⟩ := h.sample.ordinary_ready ho ha ht (hh _ le_rfl hl)
      have hr' := ih (l+1) hl (flag := false) (h.sample.boundary_solo ho ha ht).2
        (fun _ h' => hh _ ((Nat.le_succ _).trans h')) (fun he => False.elim (Bool.false_ne_true he)) (Nat.lt_succ_self _)
      apply hr'.cons (e := singleStep D g flag f)
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨(flag,f),
          List.mem_product.mpr ⟨by cases flag <;> simp,List.mem_filter.mpr
            ⟨hm,decide_eq_true hv⟩⟩,rfl⟩)
      · exact congrArg (fun u => (u,l,flag)) projection_start
      · exact congrArg (fun u => (u,l+1,false)) projection_stop
      · intro hx
        subst x
        exact solo hv.2.1 hv.2.2.2.1 (L := L) (w := w) rfl
      · rw [h.suffix hl hu ho,he]
        exact le_rfl

    have hflag : flag = false := Bool.eq_false_iff.mpr fun hflag => ho (hf hflag hl)
    subst flag
    classical
    let W := (Ico l v).filter (L.Ordinary D.T D.R (level D.a (g+1)))
    have hex : ∃ s, l < s ∧ s ≤ v ∧ (s < v → L.Ordinary D.T D.R (level D.a (g+1)) s) ∧
        ∀ t, l ≤ t → t < s → ¬ L.Ordinary D.T D.R (level D.a (g+1)) t := by
      by_cases hw : W.Nonempty
      · let s := W.min' hw
        obtain ⟨hs,ho'⟩ := mem_filter.mp (W.min'_mem hw)
        obtain ⟨hl',hu'⟩ := mem_Ico.mp hs
        refine ⟨s,lt_of_le_of_ne hl' (fun he => ho (he.symm ▸ ho')),hu'.le,
          fun _ => ho',?_⟩
        intro t ht' hu'' h'
        exact hu''.not_ge (W.min'_le _ (mem_filter.mpr
          ⟨mem_Ico.mpr ⟨ht',hu''.trans hu'⟩,h'⟩))
      exact ⟨v,hl,le_rfl,fun hv => False.elim (lt_irrefl _ hv),fun t ht hv h =>
        hw ⟨t,mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,hv⟩,h⟩⟩⟩
    obtain ⟨s,hs,hs',hs₀,hn⟩ := hex
    have hg : L.gate D.T D.R w x s ∈ D.boundary x := by
      rcases hs'.eq_or_lt with he|he
      · rw [he]; exact hb
      exact (h.sample.boundary_solo (hs₀ he) ha (he.trans_le hu)).1
    have hj : spanKey D L w x l s ∈ D.regions x :=
      Job.region_iff.mpr ⟨hs,hs'.trans hu,hp,hg⟩
    have hh' : L.High D.T D.R l (s-1) y := fun t hl' hu' => hh _ hl' (by omega)
    obtain ⟨e,he,ha',hb',hr',he'⟩ := h.whole hr ha hj hh' hn
    have hi := ih s hs' hg (fun _ ht => hh _ (hs.le.trans ht)) (flag := true) (fun _ => hs₀) hs
    apply hi.cons he ha' hb' hr'
    rcases hs'.eq_or_lt with h'|h'
    · subst s; rw [earnings_null,add_zero]; exact he'
    rw [h.before hs.le h' hu (hs₀ h')]
    exact add_le_add_left he' _

end Comparison

end Scene
end SAP.Quantitative.Saturation
