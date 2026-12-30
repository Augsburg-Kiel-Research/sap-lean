/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedMass

@[expose] public section

/-!
# Assigning the mixed comparison to its palette

For ordinary cells the task stays on its original side. Near the edge,
it uses a reserve cell on the maximizing side instead. Both lifetime
tests hold by the attained minima, independently of this choice.
-/
namespace SAP.Mixed
open Finset Tiny Cells
open Quantitative.Cutoff (e η n)
open Quantitative.Path.Sweep (Here)
open Menu (Item controls)
open Controls (path)

variable {ι : Type} [Fintype ι] {m : ℕ} {P : Classes ι} {T : Schedule P.X m}
    {rows : Answer ι} {y : ι → ℝ} {D : ι → Bool} {i : ι}
    {code : ι → Item P.X P.r m} {f : Fin m → Controls.Frame (Item P.X P.r m)}

omit [Fintype ι] in
theorem pos (hi : i ∈ tiny P rows) : 0 < z P rows i := by
  apply pos_of_mul_pos_right ((P.X.pos i).trans_le (mem_filter.mp hi).2)
  positivity

omit [Fintype ι] in
theorem near (hi : i ∈ tiny P rows) : i ∈ P.near :=
  (mem_filter.mp (mem_filter.mp hi).1).1

def retained (P : Classes ι) (rows : Answer ι) (a : ℕ) :=
  (tiny P rows).filter fun i => omitted (level (z P rows i)) ≠ a

def chosen (P : Classes ι) (rows : Answer ι) (a : ℕ) (g : ℤ) :=
  (retained P rows a).filter fun i => group a (level (z P rows i)) = g

namespace Plan
variable [LinearOrder ι] (h : Plan P T rows y code f) (hd : Position.Sides P y D)
    {a : ℕ} (ha : a ∈ range n)

include h hd in
theorem locate (hi : i ∈ tiny P rows) :
    ∃ p : Place, Use P.X y (z P rows) D i p ∧ trial.right p.2 ≤ P.r ∧
      ∀ t : Fin m, Here T i t.val →
        trial.right p.2 ≤ (controls T P.r h.layout.radius).free (f t) p.1 := by
  let s := z P rows i
  let b := inward P.X y (D i) i
  have hn := near hi
  have hs : 0 < s := pos hi
  have hm := (mem_filter.mp hi).2
  have hb : 0 ≤ b := (inward_fits h.layout.fits _).bottom i (Position.sub_near P hn)
  have hu : b ≤ (s:ℝ) :=
    (le_add_of_nonneg_right (P.X.height_pos i).le).trans (h.inward_bound hd hn)
  have hr : s ≤ P.r := (z_room _ _ _).trans (Classes.room_bounds h.layout.fits hn).2
  have hh (c : trial.Cell) (hc : trial.Location s b c) : trial.right c ≤ P.r :=
    (hc.below hu hs.le).trans hr
  rcases lt_or_ge b ((trial.γ^2*s/16:ℚ):ℝ) with ht|ht
  · obtain ⟨d,hz⟩ := maximizing P rows i
    obtain ⟨c,hc,he,hb'⟩ := trial.reserve_index hs hb ht
    refine ⟨(d,c),⟨⟨hs,hm,hc⟩,fun h => False.elim (h he),fun _ => hb'⟩,hh c hc,?_⟩
    intro t ht'
    apply le_trans _ (h.reserve (t := t) hn hz ht')
    rcases hc.access with hh|hh
    · have h₀ : (0:ℝ) < trial.γ := Rat.cast_pos.mpr trial.pos
      have hw : trial.γ^2*s/16 ≤ trial.γ*s/2 := by
        linarith only [mul_le_mul_of_nonneg_right trial.small (mul_pos trial.pos hs).le,
          mul_pos trial.pos hs]
      exact Rat.cast_le.mp (hh.trans ((mul_le_of_le_one_left hb (by linarith only [h₀])).trans
        (ht.le.trans (Rat.cast_le.mpr hw))))
    · exact hh
  · obtain ⟨c,hc,he⟩ := trial.normal_index hs ht hu
    refine ⟨(D i,c),⟨⟨hs,hm,hc⟩,fun _ => rfl,fun h => False.elim (he h)⟩,hh c hc,?_⟩
    intro t ht'
    have hw := Rat.cast_le (K := ℝ) |>.mpr (trial.ordinary c he)
    rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat] at hw
    have hg : (0:ℝ) ≤ 1 - 2*trial.γ := by
      have hh : (trial.γ:ℝ) ≤ 1/32 := by simpa using Rat.cast_le (K := ℝ) |>.mpr trial.small
      linarith
    exact Rat.cast_le.mp (hw.trans
      ((mul_le_mul_of_nonneg_left hc.lower hg).trans (h.ordinary (t := t) hd hn ht')))

def layer (h : Plan P T rows y code f) (a : ℕ) (g : ℤ) :=
  Profile.rule T ((controls T P.r h.layout.radius).profile P.X m) P.r h.layout.room.le a g

include h hd ha in
theorem place {g : ℤ} (hi : i ∈ chosen P rows a g) :
    ∃ c : Fin (palette P.r a g).card,
      Use P.X y (z P rows) D i (Profile.place P.r a g c) ∧
      (h.layer a g).Permits ((controls T P.r h.layout.radius).sweep T) i c (path f) := by
  obtain ⟨hret,rfl⟩ := mem_filter.mp hi
  obtain ⟨htiny,hk⟩ := mem_filter.mp hret
  obtain ⟨p,hp,hr,ht⟩ := h.locate hd htiny
  have hu := listed (p := p) ha (pos htiny) hk hp.source.located hr
  obtain ⟨c,hc⟩ := (Layer.index _ _ _).surjective ⟨p,hu⟩
  let g := group a (level (z P rows i))
  have he : Profile.place P.r a g c = p := congrArg Subtype.val hc
  refine ⟨c,he.symm ▸ hp,decide_eq_true ((Classes.room_bounds h.layout.fits (near htiny)).1.trans
      (Classes.room_bounds h.layout.fits (near htiny)).2),?_,?_⟩
  · intro j
    obtain ⟨t,ha',hh⟩ := h.edge_attained (near htiny) (direction j)
    refine ⟨(t,f t),(Controls.mem_path _ _).mpr rfl,?_,ha'⟩
    exact decide_eq_true (hh.trans_lt ((below_z _ _ _ _).trans_lt (under_threshold ha (pos htiny) hk)))
  · intro x hx hh
    change decide (trial.right (Profile.place P.r a g c).2 ≤
      (controls T P.r h.layout.radius).free x.2 (Profile.place P.r a g c).1) = true
    rw [he,(Controls.mem_path _ _).mp hx]
    exact decide_eq_true (ht _ hh)

end Plan
end SAP.Mixed
