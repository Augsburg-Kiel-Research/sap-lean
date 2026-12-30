/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTapeData
public import SAP.QuantitativeTimeTileMenu

@[expose] public section

/-! Enumerating admissible time edges and both endpoint states. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}

attribute [local instance 2100] Finset.decidableDforallFinset

theorem disjoint {t : ∀ x, Finset (D x).Label} (hs : Jobs e D s) (ht : Jobs e D t) :
    Runs e (fun x => decide (Disjoint (s x) (t x))) := by
  have hh : Jobs (visit e D s) (fun u => D u.w) (fun u => t u.w) := ht.capture
  apply (HasSet.forallMem hs (fun x i => i ∉ t x) (hh.has Jobs.item).compl).congr
  intro x
  simp [Finset.disjoint_left]

theorem timeEdges (hd : HasInput e D) (hs : Jobs e D s) :
    Tiles e D (fun x => Time.edges (D x).X (s x)) := by
  have hm := tile_menu hd 2 (fun _ _ _ => id) (by unfold HasStep; intros; assumption)
  exact Scan.filter hm _ (disjoint hs.capture (tasks Tiles.item.jobs hd.capture))

abbrev StateCode := ℚ × List (Job × ℚ)
def stateCode (D : Source) : Time.State D.Label ↪ StateCode where
  toFun v := (v.1,pack (D.key.prodMap (Function.Embedding.refl ℚ)) v.2)
  inj' := by
    intro x y he
    obtain ⟨hl,hs⟩ := Prod.mk.inj he
    apply Prod.ext hl
    ext i
    rw [← packed_mem (D.key.prodMap (Function.Embedding.refl ℚ)),hs,packed_mem]

abbrev HasState (e : Ω → R) (D : Ω → Source) (t : ∀ x, Time.State (D x).Label) :=
  Runs e (fun x => stateCode (D x) (t x))

theorem HasTile.src (h : HasTile e D i) (hd : HasInput e D) :
    HasState e D (fun x => (Time.course (D x).X).src (i x)) :=
  h.fst.pair (front hd h.jobs h.fst)

theorem HasTile.dst (h : HasTile e D i) (hd : HasInput e D) :
    HasState e D (fun x => (Time.course (D x).X).dst (i x)) :=
  h.snd.fst.pair (front hd h.jobs h.snd.fst)

theorem timeStates (hd : HasInput e D) (hs : Jobs e D s) :
    Scan e (fun x => Time.states (D x).X (s x)) (fun x => stateCode (D x)) := by
  have h := timeEdges hd hs
  exact Scan.append (Scan.mapTo h _ _ (Tiles.item.src hd.capture))
    (Scan.mapTo h _ _ (Tiles.item.dst hd.capture))

theorem timePoints (hd : HasInput e D) :
    Runs e (fun x => Trim.Scene.points (D x).X) :=
  Rationals.sorted (HasSet.insert ((allJobs hd).reals (fun x => (D x).X.height)
    Jobs.item.height) (.const 0))

end Low

end SAP.Runtime
