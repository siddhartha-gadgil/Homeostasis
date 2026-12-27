import NetPivots
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

def form (p : Species) (b : Weights) (e j f l d r y X Y U C H : ℝ) :=
    j*(1+p 4/p 5)*C^2+(e*(1+p 6/p 7)-e^2/2)*H^2
    - j/p 3*(r*C*(-U-C)) - e/p 0*(y*H*(X-H))
    - b.x*X*((p 0+(1-l)*p 7)/p 1*(Y-X)+l*H-X)
    - b.y*Y*((f+1)*(p 2/p 1*(X-Y)+d*(U-Y))+(1-d)*(j*C-Y))
    - b.u*U*(f*(Y-U)+j*C-U)

def valid (p : Species) (b : Weights) (e j f l d r y : ℝ) :=
  ∀ X Y U C H, 0 ≤ form p b e j f l d r y X Y U C H

def check (p : Species) (b : Weights) (e j f l d r y : ℝ) :=
  let G := (p 0+(1-l)*p 7)/p 1
  Pivots (e*(1+p 6/p 7)-e^2/2+e/p 0*y) (b.x*(1+G))
    (j*(1+p 4/p 5)+j/p 3*r) (b.u*(f+1))
    (b.y*((f+1)*(p 2/p 1+d)+(1-d))) (b.x*l+e/p 0*y)
    (b.x*G+b.y*(f+1)*(p 2/p 1)) (b.y*(1-d)*j)
    (b.u*j-j/p 3*r) (b.y*(f+1)*d+b.u*f)

theorem verified {b : Weights} {e j f l d r y : ℝ} (h : check p b e j f l d r y) :
    valid p b e j f l d r y := by
  intro X Y U C H
  unfold form
  linarith only [five h X Y U C H]

def delivery (p : Species) (o : ℝ) := (p 6+p 7+o*p 7)/p 5
def supply (p : Species) (o : ℝ) := (p 6+p 7+o*p 7+p 3+p 5)/p 2

def test (p : Species) (R e : ℝ) (b : Weights) :=
  ∀ o ∈ ({0,2*e} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
    ∀ z ∈ ({(0,0),(R,0),(0,R)} : Set (ℝ × ℝ)),
      check p b e (delivery p o) (supply p o) l d z.1 z.2

end Profile
#print axioms Profile.verified
end
end GlobalEnvZ.Crossing.Net
