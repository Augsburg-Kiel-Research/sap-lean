/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerQuadrature

@[expose] public section

/-! # A smaller uniform grid for the two one-sided inequalities

The gap only requires the lower bound on q and upper bound on the slope.
For these, eight cells of the nested integral and 768 outer cells suffice.
Eighty cells suffice for the derivative.
-/

namespace SAP.Lower.Box

def short₂ (v h : Box) : Box :=
  let p := phi v
  p*p - quadrature 8 h (density v)

def short₃ (v h : Box) : Box :=
  let p := phi v
  p*p*p - ofNat 3 * quadrature 80 h (fun r => density v r * phi (argument v r))

def outer (r : Box) :=
  density quantile r * short₂ (argument quantile r) (r/(ofNat 1-ofNat 2*r))

def gridQ (g : Box → Box) (n : ℕ) : Box :=
  let p := ofRat 5 7
  p*p*p*p - ofNat 6 * quadrature n (ofRat 1 6) g

def shortLambda : Box :=
  let a := ofRat 1 6
  let c := quantile*sqrt ((ofNat 1+a)/(ofNat 1-a))
  ofNat 1 - short₃ c (a/(ofNat 1-a))

def pieces (g : Box → Box) (k i : ℕ) := g (cell (ofRat 1 6) k i)

def segment (f : ℕ → Box) (j m : ℕ) :=
  (List.range m).foldl (fun s i => s + (f (j+i)).hi) 0

variable (f : ℕ → Box)

theorem segment_step (j m : ℕ) :
    segment f j (m+1) = segment f j m + (f (j+m)).hi := by
  unfold segment
  rw [List.range_succ,List.foldl_append];rfl

theorem segment_add (j m n : ℕ) :
    segment f j (m+n) = segment f j m + segment f (j+m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m+n.succ = m+n+1 by omega,segment_step,ih,segment_step]
    simp only [Nat.add_assoc]

theorem segment_full (n : ℕ) :
    ((List.range n).foldl (fun s i => s + f i) (ofNat 0)).hi =
      segment f 0 n := by
  induction n with
  | zero => simp [segment,ofNat]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,segment_step,Nat.zero_add]
    exact congrArg (· + (f n).hi) ih

theorem hi_mul (a b : Box) : (a*b).hi = ceil (a.hi*b.hi) scale := rfl
theorem hi_div (a b : Box) : (a/b).hi = ceil (a.hi*scale) b.lo := rfl
theorem lo_sub (a b : Box) : (a-b).lo = a.lo - b.hi := rfl

def qLower (k z : ℕ) :=
  let p := ofRat 5 7
  (p*p*p*p).lo - ceil ((ofNat 6).hi *
    ceil (ceil (z * (ofRat 1 6).hi) scale * scale) (ofNat k).lo) scale

theorem qLower_correct (g : Box → Box) (k : ℕ) :
    (gridQ g k).lo = qLower k (segment (pieces g k) 0 k) := by
  unfold gridQ quadrature qLower
  simp only [lo_sub,hi_mul,hi_div,segment_full]
  rfl

end SAP.Lower.Box
