/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTapeSection

@[expose] public section

/-!
# Height-order paths

A path can be cut at arbitrary rational heights. Only the comparison
paths need to satisfy the length budget. The maximum extensions
stored by the algorithm may be combined without checking that budget.
-/
namespace SAP.Quantitative.Trim
variable {σ W τ V : Type}

structure Survey (σ W : Type) where
  states : List σ
  options : ℚ → ℚ → σ → σ → List W
  pay : W → ℚ
  join : W → W → W
  atHeight : σ → σ → W → ℚ → σ
  Path : ℚ → ℚ → σ → σ → W → Prop
  short : W → Prop
  valid : ∀ {l r a b x}, x ∈ options l r a b → Path l r a b x
  realize : ∀ {l r a b x}, Path l r a b x → short x → ∃ y ∈ options l r a b, pay x ≤ pay y
  first : ∀ {l r a b x}, Path l r a b x → a ∈ states ∧ atHeight a b x l = a
  last : ∀ {l r a b x}, Path l r a b x → b ∈ states ∧ atHeight a b x r = b
  glue : ∀ {l u r a b c x y}, Path l u a b x → Path u r b c y →
    Path l r a c (join x y)
  add : ∀ x y, pay (join x y) = pay x + pay y
  left : ∀ {l u r a b c x y z}, Path l u a b x → Path u r b c y → z ≤ u →
    atHeight a c (join x y) z = atHeight a b x z
  right : ∀ {l u r a b c x y z}, Path l u a b x → Path u r b c y → u ≤ z →
    atHeight a c (join x y) z = atHeight b c y z
  split : ∀ {l r a c w u}, Path l r a c w → short w → l ≤ u → u ≤ r →
    ∃ b x y, w = join x y ∧ Path l u a b x ∧ Path u r b c y ∧ short x ∧ short y

namespace Survey

def product (A : Survey σ W) (B : Survey τ V) : Survey (σ × τ) (W × V) where
  states := A.states ×ˢ B.states
  options l r a b := A.options l r a.1 b.1 ×ˢ B.options l r a.2 b.2
  pay w := A.pay w.1 + B.pay w.2
  join x y := (A.join x.1 y.1,B.join x.2 y.2)
  atHeight a b w z := (A.atHeight a.1 b.1 w.1 z,B.atHeight a.2 b.2 w.2 z)
  Path l r a b w := A.Path l r a.1 b.1 w.1 ∧ B.Path l r a.2 b.2 w.2
  short w := A.short w.1 ∧ B.short w.2
  valid h := ⟨A.valid (List.mem_product.mp h).1,B.valid (List.mem_product.mp h).2⟩
  realize h hs := by
    obtain ⟨x,hx,h₁⟩ := A.realize h.1 hs.1
    obtain ⟨y,hy,h₂⟩ := B.realize h.2 hs.2
    exact ⟨(x,y),List.mem_product.mpr ⟨hx,hy⟩,add_le_add h₁ h₂⟩
  first h := ⟨List.mem_product.mpr ⟨(A.first h.1).1,(B.first h.2).1⟩,
    Prod.ext (A.first h.1).2 (B.first h.2).2⟩
  last h := ⟨List.mem_product.mpr ⟨(A.last h.1).1,(B.last h.2).1⟩,
    Prod.ext (A.last h.1).2 (B.last h.2).2⟩
  glue h g := ⟨A.glue h.1 g.1,B.glue h.2 g.2⟩
  add x y := by dsimp; rw [A.add,B.add,add_add_add_comm]
  left h g hz := Prod.ext (A.left h.1 g.1 hz) (B.left h.2 g.2 hz)
  right h g hz := Prod.ext (A.right h.1 g.1 hz) (B.right h.2 g.2 hz)
  split h hs hl hr := by
    obtain ⟨a,x₁,y₁,he,hx,hy,hx',hy'⟩ := A.split h.1 hs.1 hl hr
    obtain ⟨b,x₂,y₂,hf,hu,hv,hu',hv'⟩ := B.split h.2 hs.2 hl hr
    exact ⟨(a,b),(x₁,x₂),(y₁,y₂),Prod.ext he hf,⟨hx,hu⟩,⟨hy,hv⟩,⟨hx',hu'⟩,⟨hy',hv'⟩⟩

def reverse (A : Survey σ W) : Survey σ W where
  states := A.states
  options l r a b := A.options (-r) (-l) b a
  pay := A.pay
  join x y := A.join y x
  atHeight a b w z := A.atHeight b a w (-z)
  Path l r a b w := A.Path (-r) (-l) b a w
  short := A.short
  valid := A.valid
  realize := A.realize
  first h := A.last h
  last h := A.first h
  glue h g := A.glue g h
  add x y := (A.add y x).trans (add_comm _ _)
  left h g hz := A.right g h (neg_le_neg hz)
  right h g hz := A.left g h (neg_le_neg hz)
  split h hs hl hr := by
    obtain ⟨b,x,y,he,hx,hy,hx',hy'⟩ := A.split h hs (neg_le_neg hr) (neg_le_neg hl)
    exact ⟨b,y,x,he,hy,hx,hy',hx'⟩

end Survey

def Tape.survey {E : Type} [DecidableEq E] (D : Tape E) : Survey (Option E) (List E) where
  states := D.ends
  options := D.extensions
  pay := D.pay
  join := (· ++ ·)
  atHeight _ b es z := D.see b es z
  Path := D.Section
  short es := es.length ≤ D.bound
  valid := Tape.extensions_spec
  realize := Tape.extensions_bound
  first h := ⟨h.first,h.below le_rfl⟩
  last h := ⟨h.last,h.above le_rfl⟩
  glue h g := h.append g
  add _ _ := Tape.pay_append
  left _ g hz := g.early hz
  right h _ hz := Tape.Section.past (Tape.allows_mono h.admits hz)
  split h hs hl hr := by
    obtain ⟨b,x,y,he,hx,hy⟩ := h.cut hl hr
    rw [he,List.length_append] at hs
    exact ⟨b,x,y,he,hx,hy,(Nat.le_add_right _ _).trans hs,(Nat.le_add_left _ _).trans hs⟩

end SAP.Quantitative.Trim
