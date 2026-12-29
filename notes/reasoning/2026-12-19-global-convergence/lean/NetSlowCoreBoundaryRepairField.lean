import NetSlowCoreBoundaryRepairGap
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric
namespace Repair
variable {C b K : ℝ}

def rates6 (k : Nine.Rates) (x : Six) : Six := ![
  (-k 0-k 1)*x 0 + (-k 1)*x 1 + (-k 1)*x 2 + (k 9+k 10-k 1)*x 4,
  (-k 2)*x 0 + (-k 2-k 3-k 4)*x 1 + (-k 2)*x 2 + (-k 2)*x 4,
  (k 4)*x 1 + (-k 7)*x 2 + (k 7)*x 5,
  (k 7)*x 2 + (k 9)*x 4 + (-k 7)*x 5,
  (-k 9-k 10)*x 4,
  (k 4)*x 1 + (k 6)*x 2 + (-k 6)*x 5]

def flow (k : Nine.Rates) (x : Minor) : Minor := ![
  (-k 0-k 1)*x 0 + -(-k 1)*x 4 + -(k 9+k 10-k 1)*x 6 + (-k 2-k 3-k 4)*x 0 + (-k 2)*x 1 + (-k 2)*x 3,
  (-k 0-k 1)*x 1 + (-k 1)*x 4 + -(k 9+k 10-k 1)*x 8 + (k 4)*x 0 + (-k 7)*x 1 + -(k 7)*x 10,
  (-k 0-k 1)*x 2 + (-k 1)*x 5 + (-k 1)*x 7 + -(k 9+k 10-k 1)*x 9 + (k 7)*x 1 + (k 9)*x 3 + -(-k 7)*x 10,
  (-k 0-k 1)*x 3 + (-k 1)*x 6 + (-k 1)*x 8 + (-k 9-k 10)*x 3,
  (-k 2)*x 1 + (-k 2-k 3-k 4)*x 4 + -(-k 2)*x 8 + (-k 7)*x 4 + -(k 7)*x 11,
  (-k 2)*x 2 + (-k 2-k 3-k 4)*x 5 + (-k 2)*x 7 + -(-k 2)*x 9 + (k 7)*x 4 + (k 9)*x 6 + -(-k 7)*x 11,
  (-k 2)*x 3 + (-k 2-k 3-k 4)*x 6 + (-k 2)*x 8 + (-k 9-k 10)*x 6,
  (k 4)*x 5 + (-k 7)*x 7 + (k 7)*x 13 + (k 9)*x 8 + -(-k 7)*x 12,
  (k 4)*x 6 + (-k 7)*x 8 + (k 7)*x 14 + (-k 9-k 10)*x 8,
  (k 7)*x 8 + (-k 7)*x 14 + (-k 9-k 10)*x 9,
  -(k 4)*x 0 + -(k 6)*x 1 + (-k 6)*x 10 + (-k 0-k 1)*x 10 + (-k 1)*x 11 + (-k 1)*x 12 + (k 9+k 10-k 1)*x 14,
  -(k 6)*x 4 + (-k 6)*x 11 + (-k 2)*x 10 + (-k 2-k 3-k 4)*x 11 + (-k 2)*x 12 + (-k 2)*x 14,
  (k 4)*x 4 + (-k 6)*x 12 + (k 4)*x 11 + (-k 7)*x 12,
  (k 4)*x 5 + (k 6)*x 7 + (-k 6)*x 13 + (k 7)*x 12 + (k 9)*x 14,
  (k 4)*x 6 + (k 6)*x 8 + (-k 6)*x 14 + (-k 9-k 10)*x 14]

theorem row (k : Nine.Rates) (v : Species) (h : envzCons v = 0) :
    Hex.coord (Binding.linear k v) = rates6 k (Hex.coord v) := by
  have a : v 0+v 1+v 2+v 3+v 5+v 7 = 0 := congrFun h 0
  have d : v 4+v 5+v 6+v 7 = 0 := congrFun h 1
  have ez : v 1 = -v 0-v 2-v 3-v 5-v 7 := by linarith
  have er : v 4 = -v 5-v 6-v 7 := by linarith
  ext i
  fin_cases i <;> simp [Hex.coord,rates6,Binding.linear,Binding.A,Binding.T,Binding.Z,
    Binding.C,Binding.U,Binding.H,smul_eq_mul,ez,er] <;> ring


set_option maxHeartbeats 5200000 in
theorem flow_eq (k : Nine.Rates) (f v : Six) :
    Hex.wedge (rates6 k f) v + Hex.wedge f (rates6 k v) = flow k (Hex.wedge f v) := by
  ext i
  fin_cases i <;> simp [flow,Hex.wedge,rates6] <;> ring

theorem flow_pair (k : Nine.Rates) {u : Pair} (h : freePair u) :
    Hex.mixed u (both (Binding.linear k) u) = flow k (minors u) := by
  simp only [Hex.mixed,both,row k _ h.1.1,row k _ h.2.1,minors,flow_eq]

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.flow_pair
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
