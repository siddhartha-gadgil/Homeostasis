import NetProfileOpen
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile
def safe (p : Species) (b : Weights) (e j f l d r y : ℝ) :=
  let G := (p 0+(1-l)*p 7)/p 1
  Pivots (e*(1+p 6/p 7)-e^2/2+e/p 0*y) (b.x*(1+G))
    (j*(1+p 4/p 5)+j/p 3*r) (b.u*(f+1))
    (b.y*((f+1)*(p 2/p 1+d)+(1-d))-1) (b.x*l+e/p 0*y)
    (b.x*G+b.y*(f+1)*(p 2/p 1)) (b.y*(1-d)*j)
    (b.u*j-j/p 3*r) (b.y*(f+1)*d+b.u*f)


def amount (p : Species) := p 4+p 5+p 6+p 7

set_option maxHeartbeats 650000 in
theorem open_check (p : Species) (hp : ∀ i, 0 < p i) (b : Weights) (e o l d u v : ℝ)
    (h : safe p b e (delivery p o) (supply p o) l d (u*amount p) (v*amount p)) :
    ∀ᶠ z in 𝓝 p, check z b e (delivery z o) (supply z o) l d (u*amount z) (v*amount z) := by
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p5 := hp 5
  have p7 := hp 7
  have hj : ContinuousAt (fun q : Species => delivery q o) p := by
    unfold delivery; fun_prop (disch := positivity)
  have hf : ContinuousAt (fun q : Species => supply q o) p := by
    unfold supply; fun_prop (disch := positivity)
  have ha : ContinuousAt amount p := by unfold amount; fun_prop
  have h0 : ContinuousAt (fun q : Species => e/q 0) p :=
    continuousAt_const.div (continuous_apply _).continuousAt p0.ne'
  have h3 : ContinuousAt (fun q : Species => delivery q o/q 3) p :=
    hj.div
      (continuous_apply _).continuousAt p3.ne'
  unfold check
  dsimp only
  apply open_pivots
  all_goals first | exact h | fun_prop (disch := positivity)

set_option maxHeartbeats 5500000 in
theorem margin :
    ∀ o ∈ ({0,2*40} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
    ∀ z ∈ ({(0,0),(1,0),(0,1)} : Set (ℝ × ℝ)),
      safe sample weights 40 (delivery sample o) (supply sample o) l d
        (z.1*amount sample) (z.2*amount sample) := by
  intro o ho l hl d hd z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ho hl hd hz
  rcases ho with rfl|rfl <;> rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;>
    norm_num [safe,Pivots,delivery,supply,sample,weights,amount]

#print axioms open_check
#print axioms margin
end Profile
end
end GlobalEnvZ.Crossing.Net
