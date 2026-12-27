import NetCubeAround
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

def slow (k : Nine.Rates) (m : ℝ) := k 6/(k 7+k 6+m)
def off (k : Nine.Rates) (m : ℝ) := k 9/(k 10+k 9+m)

def adjust (o d i n : ℝ) (v : Vec) : Vec :=
  ![o*v 0,(1-d)*v 1,v 2,(1-i)*v 3,(1-n)*v 4,v 5]

set_option maxHeartbeats 2500000 in
theorem adjust_flow (hk : ∀ j, 0 < k j) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (r y : ℝ) (v : Vec) :
    motion p (adp k m) (atp k m) m (k 10) r y v =
    adjust (k 10) (atp k m) (slow k m) (off k m)
      (flow p (adp k m) m (k 10) (k 3) (k 6) (k 9) r y v) := by
  have p2 := hp.1 2
  have p5 := hp.1 5
  obtain ⟨j,f,_,_⟩ := rates hk hm hp
  unfold delivery at j
  unfold Profile.supply at f
  field_simp at j f
  have ej : (k 10*p 7+m*(p 6+p 7))/p 5 = k 7 := by field_simp; linarith only [j]
  have ef : (k 10*p 7+m*(p 6+p 7+p 3+p 5))/p 2 = k 4 := by field_simp; linarith only [f]
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h3 := hp.1 3
  have h4 := hp.1 4
  have h6 := hp.1 6
  have hd := add_pos (add_pos (hk 3) (hk 4)) hm
  have hi := add_pos (add_pos (hk 7) (hk 6)) hm
  have hn := add_pos (add_pos (hk 10) (hk 9)) hm
  unfold motion flow
  rw [ej,ef]
  ext j
  fin_cases j <;> simp [adjust,atp,slow,off] <;> field_simp <;> ring


set_option maxHeartbeats 2000000 in
theorem scale_motion (hs : 0 < s) (hp : ∀ i, 0 < p i) (l d m o r y : ℝ) (v : Vec) :
    motion (s • p) l d m o r y v = motion p l d m o (r/s) (y/s) v := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  have h6 := hp 6
  ext i
  fin_cases i <;> simp [motion] <;> field_simp <;> ring_nf <;> simp


#print axioms adjust_flow
#print axioms scale_motion
end Cube
end
end GlobalEnvZ.Crossing.Net
