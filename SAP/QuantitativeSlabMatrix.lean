/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabBand

@[expose] public section

/-!
# Tables of height bands

Each entry records its two endpoint states. Multiplication chooses
an intermediate state and retains a highest scoring continuation
per endpoint pair. A comparison can specify a reference state at
each height, without revealing any of them to the search.
-/
namespace SAP.Quantitative.Trim
open Finset
variable {ι σ W : Type}

abbrev Matrix (ι σ W : Type) := List ((σ × σ) × Piece ι W)
abbrev Block (ι σ W : Type) := σ → σ → List (Piece ι W)

namespace Matrix
variable [LinearOrder ι] [DecidableEq σ] (D : Survey σ W) (X : Instance ι)
    (test : Test ι σ) (roof l r : ℚ) (P Q : Matrix ι σ W) (read : ℚ → σ)

def tabulate (f : Block ι σ W) : Matrix ι σ W :=
  (D.states ×ˢ D.states).flatMap (fun ac => (f ac.1 ac.2).map (fun v => (ac,v)))

def get (a c : σ) :=
  (P.filter (fun p => decide (p.1 = (a,c)))).map Prod.snd

def via (a c : σ) := D.states.flatMap fun b =>
  (get P a b).flatMap fun p => (get Q b c).map (D.fill p)

def merge := tabulate D (fun a c => ((via D P Q a c).argmax (D.score X)).toList)

def gap : Matrix ι σ W :=
  tabulate D (fun a b => (D.options l r a b).map (fun x => ⟨x,⟨∅,fun _ => 0⟩⟩))

def Sound := ∀ a c p, ((a,c),p) ∈ P → Band D X test roof l r a c p

def Earn (g : ℚ) :=
  ∀ a c x, D.Path l r a c x → D.short x → Regular D test l r a c →
    (∀ z, l ≤ z → z ≤ r → read z = D.atHeight a c x z) →
    ∃ p, ((a,c),p) ∈ P ∧ D.pay x + g ≤ D.score X p

theorem merge_size : (merge D X P Q).length ≤ D.states.length * D.states.length := by
  have aux {α β : Type} (ls : List α) (f : α → Option β) :
      (ls.flatMap fun i => (f i).toList.map (fun v => (i,v))).length ≤ ls.length := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,add_comm]
      exact Nat.add_le_add ih Option.length_toList_le
  exact (aux (D.states ×ˢ D.states) (fun ac => (via D P Q ac.1 ac.2).argmax (D.score X))).trans
    (List.length_product _ _).le

variable {D X test roof l r P Q read} {a b c : σ} {p q w : Piece ι W} {u : ℚ}
    {f : Block ι σ W} {g h : ℚ}

omit [LinearOrder ι] [DecidableEq σ] in
theorem mem_tabulate : ((a,c),p) ∈ tabulate D f ↔ a ∈ D.states ∧ c ∈ D.states ∧ p ∈ f a c := by
  simp [tabulate,and_assoc]

omit [LinearOrder ι] in
theorem mem_get : p ∈ get P a c ↔ ((a,c),p) ∈ P := by
  simp [get]

theorem mem_via : w ∈ via D P Q a c ↔ ∃ b ∈ D.states, ∃ p q,
    ((a,b),p) ∈ P ∧ ((b,c),q) ∈ Q ∧ D.fill p q = w := by
  simp only [via,List.mem_flatMap,List.mem_map,mem_get]
  constructor
  · rintro ⟨b,hb,p,hp,q,hq,e⟩; exact ⟨b,hb,p,q,hp,hq,e⟩
  · rintro ⟨b,hb,p,q,hp,hq,e⟩; exact ⟨b,hb,p,hp,q,hq,e⟩

omit [LinearOrder ι] [DecidableEq σ] in
theorem sound_gap : Sound D X test roof l r (gap D l r) := by
  intro a c p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (mem_tabulate.mp hp).2.2
  exact Band.empty (D.valid hx)

omit [LinearOrder ι] [DecidableEq σ] in
theorem earn_gap : Earn D X test l r (gap D l r) read 0 := by
  intro a c x hx hs _ _
  obtain ⟨y,hy,hp⟩ := D.realize hx hs
  refine ⟨⟨y,⟨∅,fun _ => 0⟩⟩,mem_tabulate.mpr
    ⟨(D.first hx).1,(D.last hx).1,List.mem_map.mpr ⟨_,hy,rfl⟩⟩,?_⟩
  simpa [Survey.score,Instance.value] using hp

theorem Sound.merge (hP : Sound D X test roof l u P) (hQ : Sound D X test roof u r Q)
    (hl : l ≤ u) (hr : u ≤ r) (hu : u < roof) :
    Sound D X test roof l r (Matrix.merge D X P Q) := by
  intro a c w hw
  have hh := Option.mem_toList.mp (mem_tabulate.mp hw).2.2
  obtain ⟨b,_,p,q,hp,hq,rfl⟩ := mem_via.mp (List.argmax_mem hh)
  exact (hP _ _ _ hp).join (hQ _ _ _ hq) hl hr hu

theorem Earn.merge (hP : Sound D X test roof l u P) (hQ : Sound D X test roof u r Q)
    (hp : Earn D X test l u P read g) (hq : Earn D X test u r Q read h)
    (hl : l ≤ u) (hr : u ≤ r) (hu : u < roof) :
    Earn D X test l r (Matrix.merge D X P Q) read (g+h) := by
  intro a c w hw hs he hm
  obtain ⟨b,x,y,hxy,hx,hy,sx,sy⟩ := D.split hw hs hl hr
  obtain ⟨p,hp',hp''⟩ := hp a b x hx sx (he.left hy hr) (by
    intro z h₁ h₂; rw [hm z h₁ (h₂.trans hr),hxy,D.left hx hy h₂])
  obtain ⟨q,hq',hq''⟩ := hq b c y hy sy (he.right hx hl) (by
    intro z h₁ h₂; rw [hm z (hl.trans h₁) h₂,hxy,D.right hx hy h₁])
  have hv : D.fill p q ∈ via D P Q a c :=
    mem_via.mpr ⟨b,(D.first hy).1,p,q,hp',hq',rfl⟩
  cases ha : (via D P Q a c).argmax (D.score X) with
  | none => exact (List.ne_nil_of_mem hv (List.argmax_eq_none.mp ha)).elim
  | some z =>
    refine ⟨z,mem_tabulate.mpr
      ⟨(D.first hw).1,(D.last hw).1,Option.mem_toList.mpr ha⟩,le_trans ?_
      (List.le_of_mem_argmax hv ha)⟩
    rw [hxy,D.add,D.score_fill _ ((hP _ _ _ hp').disjoint (hQ _ _ _ hq') hl hr hu he)]
    linarith only [hp'',hq'']

end Matrix
end SAP.Quantitative.Trim
