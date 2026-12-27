import NetRatioCubeLoadTotals
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def J (p : Species) (M o : ℝ) := (o*p 7+M*(p 6+p 7))/p 5
def F (p : Species) (m M o : ℝ) := (o*p 7+M*(p 6+p 7)+m*(p 3+p 5))/p 2

def motion (p : Species) (t l d m M o r y : ℝ) (v : Vec) : Vec :=
  let j := J p M o
  let f := F p m M o
  ![o*(((p 0+(1-l)*p 7)/p 1)*(v 1-v 0)+l*v 4-v 0),
    (f+m)*((p 2/p 1)*(v 0-v 1)+d*(v 2-v 1))+t*(1-d)*(j*v 3-m*v 1),
    (f+m)*(v 1-v 2)+t*(j*v 3-m*v 1),
    (j+m)*(p 5/(p 3*(p 4+p 5))*(-r*(v 2+v 3)-p 3*v 5)-v 3),
    (o+m)*(p 7/(p 0*(p 6+p 7))*(y*(v 0-v 4)+p 0*v 5)-v 4),
    j*v 3-o*v 4-M*v 5]

def loss5 (p : Species) (t l d m M o r y X Y U C H : ℝ) :=
  let j := J p M o
  let f := F p m M o
  j*((p 4+p 5)/p 5)*C^2+(40*((p 6+p 7)/p 7)-800)*M*H^2
    -j/p 3*r*C*(-U-C)-40*M/p 0*y*H*(X-H)
    -24000*M*X*((p 0+(1-l)*p 7)/p 1*(Y-X)+l*H-X)
    -88*Y*((f+m)*(p 2/p 1*(X-Y)+d*(U-Y))+t*(1-d)*(j*C-m*Y))
    -39*U*((f+m)*(Y-U)+t*(j*C-m*Y))

def piv (p : Species) (t l d m o r y e : ℝ) :=
  let j := J p 1 o
  let f := F p m 1 o
  let g := (p 0+(1-l)*p 7)/p 1
  Pivots (40*((p 6+p 7)/p 7)-800+40/p 0*y) (24000*(1+g))
    (j*((p 4+p 5)/p 5)+j/p 3*r) (39*(f+m))
    (88*((f+m)*(p 2/p 1+d)+t*(1-d)*m)-e) (24000*l+40/p 0*y)
    (24000*g+88*(f+m)*(p 2/p 1)) (88*t*(1-d)*j)
    (39*t*j-j/p 3*r) (88*(f+m)*d+39*(f+m-t*m))

def pass (p : Species) (t l d m M o r y : ℝ) :=
  ∀ X Y U C H, 0 ≤ loss5 p t l d m M o r y X Y U C H

theorem verify {t l d o r y : ℝ} (h : piv p t l d m o r y 0) :
    pass p t l d m 1 o r y := by
  intro X Y U C H
  unfold loss5
  linear_combination five h X Y U C H

def tests (p : Species) (e : ℝ) :=
  ∀ t ∈ ({0,1} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
  ∀ m ∈ ({0,1} : Set ℝ), ∀ o ∈ ({0,80} : Set ℝ),
  ∀ z ∈ ({(0,0),(1,0),(0,1)} : Set (ℝ × ℝ)),
    piv p t l d m o (z.1*amount p) (z.2*amount p) e

set_option maxHeartbeats 24000000 in
theorem check96 : tests sample 1 := by
  intro t ht l hl d hd m hm o ho z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht hl hd hm ho hz
  rcases ht with rfl|rfl <;> rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hm with rfl|rfl <;> rcases ho with rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
    norm_num [piv,J,F,sample,amount,Pivots]

#print axioms check96
end Partition
end
end GlobalEnvZ.Crossing.Net
