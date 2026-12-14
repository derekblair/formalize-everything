module

public import Humphreys.Ch6.Diagrams

/-! # Rank-two tensor calculations

Write A(p) for the signed orbit of p + δ. Steinberg's double sum
convolves A(p) A(q) with the partition function. Multiplying through
by the denominator (Lemma 24.1C) gives the finite identity checked
here, A(p) A(q) = A(0) ∑ n(r) A(r). For Exercise 10 we instead
multiply the second alternant by the first expanded diagram, as in
Exercise 9. All exponents and both signs are retained. -/

public section
namespace HumphreysCh6

abbrev Signed := List Point × List Point

def timesSigned (x y : Signed) : Signed :=
  (convolve x.1 y.1 ++ convolve x.2 y.2, convolve x.1 y.2 ++ convolve x.2 y.1)

def sumAlternants (k : ℤ) (ps : List Point) : Signed :=
  (ps.flatMap fun p => (alternating k p).1, ps.flatMap fun p => (alternating k p).2)

def SameSum (x y : Signed) := (x.1 ++ y.2).Perm (x.2 ++ y.1)

def SteinbergIdentity (k : ℤ) (p q : Point) (ps : List Point) :=
  SameSum (timesSigned (alternating k p) (alternating k q))
    (timesSigned (alternating k (0,0)) (sumAlternants k ps))

def DiagramIdentity (k : ℤ) (D : Diagram) (q : Point) (ps : List Point) :=
  SameSum (timesSigned (expand k D, []) (alternating k q)) (sumAlternants k ps)

def gProduct : List Point := [(1,1),(2,0),(1,0)]
def aProduct : List Point := [(1,1),(0,0)]

def gDegree (p : Point) : ℤ :=
  let x := p.1+1
  let y := p.2+1
  x*y*(x+y)*(x+2*y)*(x+3*y)*(2*x+3*y)/120

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem exercise_24_5 :
    SteinbergIdentity 3 (1,0) (0,1) gProduct ∧
    gProduct.map gDegree = [64,27,7] ∧
    (gProduct.map gDegree).sum = gDegree (1,0) * gDegree (0,1) := by
  refine ⟨?_, by decide, by decide⟩
  apply bySorting
  decide +kernel

theorem exercise_24_6 : SteinbergIdentity 1 (1,0) (0,1) aProduct := by
  apply bySorting
  decide +kernel

theorem exercise_24_10 :
    WeylIdentity 3 (1,0) [((1,0),1),((0,0),1)] ∧
    DiagramIdentity 3 [((1,0),1),((0,0),1)] (0,1) gProduct ∧
    WeylIdentity 1 (1,0) [((1,0),1)] ∧
    DiagramIdentity 1 [((1,0),1)] (0,1) aProduct := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply bySorting <;> decide +kernel

theorem exercise_24_11 : DiagramIdentity 1 [((1,1),1),((0,0),2)] (1,2)
    [(2,3),(3,1),(0,4),(1,2),(1,2),(2,0),(0,1)] := by
  apply bySorting
  decide +kernel

end HumphreysCh6
