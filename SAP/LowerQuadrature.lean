/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerInterval

@[expose] public section

/-! # Executable fixed-point quadrature for the two scalar enclosures

This is a numerical reproducibility check. Theorems about individual
outward rounding operations are in `LowerInterval`. Evaluation of this
program is separate from the hypotheses on the Gaussian integrals.
-/

namespace SAP.Lower.Box

/-- The two arguments are enclosures for the lower and upper endpoints. -/
def hull (a b : Box) : Box := ⟨a.lo,b.hi⟩

def exactGrid (a : ℕ) : Box := ⟨a,a⟩

def arctanInv (b : ℕ) : Box :=
  let lower := (List.range 10).foldl (fun s i =>
    s + ofRat 1 (b^(4*i+1)*(4*i+1)) - ofRat 1 (b^(4*i+3)*(4*i+3))) (ofNat 0)
  hull lower (lower + ofRat 1 (b^41*41))

def piBox := ofNat 16 * arctanInv 5 - ofNat 4 * arctanInv 239

def series (n : ℕ) (u x : Box) (divisor : ℕ → ℕ) : Box :=
  let p := (List.range (2*n-1)).foldl (fun p i =>
    let k := i+1
    let a := p.2*x/ofNat k
    let term := a / ofNat (divisor k)
    (if k%2 = 1 then p.1-term else p.1+term, a)) (u,u)
  hull p.1 (p.1 + (p.2*x/ofNat (2*n))/ofNat (divisor (2*n)))

def expAt (x : Box) := series 8 (ofNat 1) x (fun _ => 1)
def expNeg (x : Box) := hull (expAt (exactGrid x.hi)) (expAt (exactGrid x.lo))

def phiAt (v : Box) :=
  ofRat 1 2 + series 6 v (v*v/ofNat 2) (fun k => 2*k+1) / sqrt (ofNat 2*piBox)
def phi (v : Box) := hull (phiAt (exactGrid v.lo)) (phiAt (exactGrid v.hi))

def density (v r : Box) :=
  expNeg (v*v/(ofNat 1-r)) / (ofNat 2*piBox*sqrt (ofNat 1-r*r))

def argument (v r : Box) :=
  v*sqrt ((ofNat 1+r)/((ofNat 1-r)*(ofNat 1-ofNat 2*r)))

def cell (h : Box) (n i : ℕ) := h * hull (ofRat i n) (ofRat (i+1) n)

def quadrature (n : ℕ) (h : Box) (g : Box → Box) : Box :=
  let sum := (List.range n).foldl (fun a i => a + g (cell h n i)) (ofNat 0)
  sum * h / ofNat n

def g₂ (v h : Box) : Box :=
  let p := phi v
  p*p - quadrature 96 h (density v)

def g₃ (v h : Box) : Box :=
  let p := phi v
  p*p*p - ofNat 3 * quadrature 1024 h (fun r => density v r * phi (argument v r))

def quantile : Box := ⟨56594882193280682255,56594882193286366597⟩

def qEstimate : Box :=
  let p := ofRat 5 7
  p*p*p*p - ofNat 6 * quadrature 1024 (ofRat 1 6) (fun r =>
    density quantile r * g₂ (argument quantile r) (r/(ofNat 1-ofNat 2*r)))

def lambdaEstimate : Box :=
  let a := ofRat 1 6
  let c := quantile*sqrt ((ofNat 1+a)/(ofNat 1-a))
  ofNat 1 - g₃ c (a/(ofNat 1-a))

end SAP.Lower.Box
