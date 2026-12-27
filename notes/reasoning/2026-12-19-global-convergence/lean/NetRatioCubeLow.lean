import NetRatioCubeFast
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube
open Coupled Coupled.Wide Profile Cube

def loss5 (l d m M o r y X Y U C H : ℝ) :=
  let J := (o+200*M)/3
  let F := (o+200*M+13*m)/5
  200*J*C^2+7200*M*H^2-J/10*r*C*(-U-C)-40*M*y*H*(X-H)
    -24000*M*X*((1-l/2)*(Y-X)+l*H-X)
    -88*Y*((F+m)*(5/2*(X-Y)+d*(U-Y))+(1-d)*(J*C-m*Y))
    -39*U*(F*(Y-U)+J*C-m*U)

def pass (l d m M o r y : ℝ) := ∀ X Y U C H, 0 ≤ loss5 l d m M o r y X Y U C H

def piv (l d m o r y : ℝ) :=
  let J := (o+200)/3
  let F := (o+200+13*m)/5
  Pivots (7200+40*y) (24000*(2-l/2)) (200*J+J/10*r) (39*(F+m))
    (88*((F+m)*(5/2+d)+(1-d)*m)) (24000*l+40*y)
    (24000*(1-l/2)+88*(F+m)*(5/2)) (88*(1-d)*J)
    (39*J-J/10*r) (88*(F+m)*d+39*F)

theorem verify {l d o r y : ℝ} (h : piv l d m o r y) :
    pass l d m 1 o r y := by
  intro X Y U C H
  unfold loss5
  linear_combination five h X Y U C H

set_option maxHeartbeats 8500000 in
theorem check48 :
    ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
    ∀ m ∈ ({0,1} : Set ℝ), ∀ o ∈ ({0,80} : Set ℝ),
    ∀ z ∈ ({(0,0),(800,0),(0,800)} : Set (ℝ × ℝ)), piv l d m o z.1 z.2 := by
  intro l hl d hd m hm o ho z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hl hd hm ho hz
  rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases hm with rfl|rfl <;>
    rcases ho with rfl|rfl <;> rcases hz with rfl|rfl|rfl <;> norm_num [piv,Pivots]

#print axioms check48
end RatioCube
end
end GlobalEnvZ.Crossing.Net
