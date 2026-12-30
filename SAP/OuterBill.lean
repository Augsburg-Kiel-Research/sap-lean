/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterIdent

@[expose] public section

/-! The two systems of payment segments are drawn in the same picture.
Every copy pays only in its own system. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open scoped Classical
noncomputable section

theorem in_collection {α : Type} {t : Finset α} {B : Bands α} {e : Bands.Segment α} :
    e ∈ B.collection t ↔ ∃ p ∈ t, e ∈ B.pay p := mem_biUnion

variable {ι : Type} [DecidableEq ι] {X : Instance ι}

abbrev Item (X : Instance ι) := Bands.Segment (Place X) × Bool
def key (i : Copy X) : Item X := (.inl i.1,i.2)

omit [DecidableEq ι] in
theorem injective : Function.Injective (key (X := X)) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  simp only [key,Prod.mk.injEq,Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

def add (a : Bool) (p : Place X) : Copy X := (p,a)
def lift (a : Bool) (e : Bands.Segment (Place X)) : Item X := (e,a)

variable (s : Bool → Finset (Place X)) (B : Bool → Bands (Place X))
    (F : Copy X → Pane) (z : Bool → Place X → ℚ)

def both := (s false).image (add false) ∪ (s true).image (add true)
def pay (i : Copy X) := ((B i.2).pay i.1).image (lift i.2)
def paid := Payments.segments (both s) (pay B)

omit [DecidableEq ι] in
theorem few (i : Copy X) : (pay B i).card ≤ 4 :=
  card_image_le.trans ((B i.2).at_most_four _)
omit [DecidableEq ι] in
theorem self (i : Copy X) : key i ∈ pay B i :=
  mem_image.mpr ⟨.inl i.1,bar_mem _ _,rfl⟩

theorem mem_both (p : Place X) (a : Bool) : (p,a) ∈ both s ↔ p ∈ s a := by
  cases a <;> simp [both,add]

theorem mem_paid (e : Bands.Segment (Place X)) (a : Bool) :
    (e,a) ∈ paid s B ↔ e ∈ (B a).collection (s a) := by
  constructor
  · intro h
    obtain ⟨⟨p,c⟩,hp,he⟩ := mem_biUnion.mp h
    obtain ⟨d,hd,he⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact in_collection.mpr ⟨p,(mem_both s p c).mp hp,hd⟩
  · intro h
    obtain ⟨p,hp,he⟩ := in_collection.mp h
    exact mem_biUnion.mpr ⟨(p,a),(mem_both s p a).mpr hp,mem_image.mpr ⟨e,he,rfl⟩⟩

def hull (T : Set ℚ) : Span :=
  if h : ∃ v : Span, ∀ x, x ∈ T ↔ v.Has x then h.choose else singletonSpan 0

def win : Item X → Window
  | (.inl p,a) => (F (p,a)).post
  | (.inr (p,T),a) => ⟨hull T,singletonSpan (z a p)⟩

theorem on_fragment {p : Place X} {a : Bool} {T : Set ℚ} {x y : ℚ}
    (h : (.inr (p,T),a) ∈ paid s B) :
    (win F z (.inr (p,T),a)).on x y ↔ x ∈ T ∧ z a p = y := by
  have he := (B a).paid_closed ((mem_paid s B _ _).mp h)
  simp only [win,Window.on,hull,dite_eq_left he,single]
  exact and_congr_left fun _ => (he.choose_spec x).symm

theorem overlap {p : Place X} {a : Bool} {T U : Set ℚ} {x : ℚ}
    (h : (.inr (p,T),a) ∈ paid s B) (h' : (.inr (p,U),a) ∈ paid s B)
    (ht : x ∈ T) (hu : x ∈ U) : T = U := by
  obtain ⟨_,_,rfl⟩ := (B a).paid_fragment ((mem_paid s B _ _).mp h)
  obtain ⟨_,_,rfl⟩ := (B a).paid_fragment ((mem_paid s B _ _).mp h')
  exact Span.same ht hu

end
end SAP.Outer
