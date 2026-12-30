/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneLists
public import SAP.QuantitativeOwnerMenu

@[expose] public section

/-! # Uniform encoding of the sweep scene and of boundary data -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

abbrev MeterCode := List ℚ
def meterKey := singletonKey (Function.Embedding.refl ℚ)

namespace Source

variable (D : Source)

abbrev TallCode := Job × Triple × ℕ
abbrev FloorCode := Job × Triple × ℕ × ℕ × ℕ × ReplyCode × ReplyCode
abbrev ActorCode := FloorCode × ReplyCode × ReplyCode
abbrev LiveCode := FloorCode × ReplyCode
abbrev FenceCode := MeterCode × MeterCode × List TallCode × List LiveCode
abbrev ViewCode := ℕ × MeterCode × MeterCode × MeterCode × ℚ × List TallCode × List ActorCode
abbrev VertexCode := FenceCode × ℕ × Bool
abbrev RegionCode := (ℕ × ℕ) × FenceCode × FenceCode

def mark : TallTag D.Label ↪ TallCode where
  toFun t := (D.key t.id,tallKey t.label,t.witness)
  inj' := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simp_all

def body : FloorTag D.Label ↪ FloorCode where
  toFun t := (D.key t.id,floorKey t.label,t.witness,t.birth,t.death,replyKey t.head,replyKey t.tail)
  inj' := by rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h; simp_all

def actor : Crossing D.Label ↪ ActorCode where
  toFun t := (D.body t.tag,replyKey t.before,replyKey t.after)
  inj' := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simp_all

def live : Ongoing D.Label ↪ LiveCode where
  toFun t := (D.body t.tag,replyKey t.state)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ h; simp_all

def fence : Fence D.Label ↪ FenceCode where
  toFun t := (meterKey t.previous,meterKey t.following,pack D.mark t.tall,pack D.live t.floor)
  inj' := by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h; simp_all

def view : Scene.Frame D.Label ↪ ViewCode where
  toFun t := (t.t,meterKey t.previous,meterKey t.reading,meterKey t.following,t.slack,
    pack D.mark t.tall,pack D.actor t.floor)
  inj' := by rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h; simp_all

def vertex : Scene.Vertex D.Label ↪ VertexCode where
  toFun t := (D.fence t.1,t.2)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ h; simp_all

def region : Scene.Region D.Label ↪ RegionCode where
  toFun t := ((t.l,t.v),D.fence t.P,D.fence t.B)
  inj' := by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h; simp_all

end Source

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}

structure HasScene (e : Ω → R) (D : Ω → Source) {m : Ω → ℕ}
    (J : ∀ x, Scene.Job (D x).X (m x)) : Prop where
  data : HasInput e D
  times : Runs e m
  first : HasTab e D (fun x => (J x).T.first)
  last : HasTab e D (fun x => (J x).T.last)
  radius : Runs e (fun x => (J x).R)
  menu : (∀ x, (J x).M = Scene.menu (D x).X (J x).R) ∨
    ∃ d : ℚ, ∀ x, (J x).M = Quantitative.Owner.menu (D x).X (J x).R d
  side : Runs e (fun x => (J x).side)
  shift : Runs e (fun x => (J x).a)
  seed : ∀ {Γ : Type 1} {T : Type} [Code T] (p : Γ → Ω) {r : Γ → T},
    Runs r (fun x => e (p x)) →
    ∀ {l v : Γ → ℕ}, Runs r l → Runs r v →
      HasAnswer r (fun x => D (p x)) (fun x => (J (p x)).seed (l x) (v x))

theorem HasScene.base (h : HasScene e D J) (p : Γ → Ω) {r : Γ → A}
    (k : Runs r (fun x => e (p x))) : HasScene r (fun x => D (p x)) (fun x => J (p x)) where
  data := h.data.base (p := p) k
  times := h.times.base (p := p) k
  first := h.first.base (p := p) k
  last := h.last.base (p := p) k
  radius := h.radius.base (p := p) k
  menu := h.menu.imp (fun q x => q (p x)) (by
    rintro ⟨d,q⟩
    exact ⟨d,fun x => q (p x)⟩)
  side := h.side.base (p := p) k
  shift := h.shift.base (p := p) k
  seed q _ hk _ _ hl hv := h.seed (p ∘ q) (k.base (p := q) hk) hl hv

theorem HasScene.capture (h : HasScene e D J)
    {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A} :
    HasScene (read l e a) (fun u => D u.w) (fun u => J u.w) :=
  h.base Cursor.w (Runs.input _).fst

end SAP.Runtime
