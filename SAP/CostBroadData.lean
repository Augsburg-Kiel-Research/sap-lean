/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadGrid
public import SAP.CostBroadSum
public import SAP.RuntimeTrimMatrix
public import SAP.QuantitativeTimeBookAccess

@[expose] public section

/-! Encoding the stock of candidate tasks and the entries of the wide-slab table. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Book
variable {S W : Type} [Code W] (P : Book S W)
abbrev Bundle := Broad.Stock P.D.Label
abbrev Item := Broad.Entry P.D.Label P.W
abbrev Batch := Broad.Pool P.D.Label P.σ P.W
abbrev Pages := Broad.Table P.D.Label P.σ P.W

def stock (D : Source) (s : Broad.Stock D.Label) :=
  (pack D.key s.jobs, D.tab s.L, D.tab s.R)
def item (f : P.Item) := (P.path f.x, stock P.D f.S, f.k)
def line (v : (P.σ × P.σ) × P.Item) := (P.pair v.1,P.item v.2)
def batch (p : P.Batch) := p.map P.line

def trial (v : ℚ) (j : P.D.Label) : Broad.Trial P.D.Label P.σ P.W :=
  ⟨P.survey,P.D.X,P.test,v,j⟩
end Book

variable {Ω Γ : Type 1} {R A S W : Type} [Code R] [Code A] [Code S] [Code W]
    {e : Ω → R} {P : Ω → Book S W}
    {a b c d : ∀ x, (P x).σ} {l r : Ω → ℚ} {G : Ω → Broad.Grid}
    {Q : Ω → Broad.Cell} {j i : ∀ x, (P x).D.Label}
    {v : Ω → ℚ} {k : Ω → ℕ} {n : Ω → ℤ}
    {u w : ∀ x, (P x).Bundle}
    {f g z : ∀ x, (P x).Item}
    {F : ∀ x, (P x).Pages} {p q t : ∀ x, (P x).Batch}

abbrev Bundled (e : Ω → R) (P : Ω → Book S W) (u : ∀ x, (P x).Bundle) :=
  Runs e (fun x => Book.stock (P x).D (u x))
abbrev Listed (e : Ω → R) (P : Ω → Book S W) (f : ∀ x, (P x).Item) :=
  Runs e (fun x => (P x).item (f x))
abbrev Items (e : Ω → R) (P : Ω → Book S W) (f : ∀ x, List (P x).Item) :=
  Scan e f (fun x => (P x).item)
abbrev Batch (e : Ω → R) (P : Ω → Book S W) (p : ∀ x, (P x).Batch) :=
  Scan e p (fun x => (P x).line)

omit [Code S] in
theorem Bundled.jobs (h : Bundled e P u) :
    Jobs e (fun x => (P x).D) (fun x => (u x).jobs) := h.fst
omit [Code S] in
theorem Bundled.left (h : Bundled e P u) :
    HasTab e (fun x => (P x).D) (fun x => (u x).L) := h.snd.fst
omit [Code S] in
theorem Bundled.right (h : Bundled e P u) :
    HasTab e (fun x => (P x).D) (fun x => (u x).R) := h.snd.snd
omit [Code S] in
theorem Listed.path (h : Listed e P f) :
    HasWord e P (fun x => (f x).x) := h.fst
omit [Code S] in
theorem Listed.stock (h : Listed e P f) :
    Bundled e P (fun x => (f x).S) := h.snd.fst
omit [Code S] in
theorem Listed.count (h : Listed e P f) :
    Runs e (fun x => (f x).k) := h.snd.snd

theorem Listed.output (h : Listed e P f) (hp : HasBook e P) :
    HasPiece e P (fun x => Broad.output (P x).D.X (f x)) :=
  h.path.pair (Greedy.solve hp.data h.stock.left h.stock.right h.stock.jobs)

end SAP.Runtime.Low
