import NetSlowCoreBoundaryRepairBinding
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


theorem rate (P : Op) (hc : C ∈ Icc 1 4) (k : Nine.Rates)
    {u : Pair} (hu : freePair u) (i : Fin 9) :
    fderiv ℝ (gauge C P i) u (both (Binding.linear k) u) =
      2*innerQ C (P (tr i (minors u))) (P (tr i (op k (minors u)))) := by
  let w := both (Binding.linear k) u
  have d : HasDerivAt (fun t : ℝ => P (tr i (minors (u+t • w))))
      (P (tr i (mixed u w))) 0 :=
    P.hasFDerivAt.comp_hasDerivAt 0 ((tr i).hasFDerivAt.comp_hasDerivAt 0 (minor_deriv u w))
  have e := ((smoothQ C 0).differentiable one_ne_zero
    (P (tr i (minors u)))).hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)
  rw [quad_rate,show mixed u w = op k (minors u) by rw [op_apply]; exact flow_pair k hu] at e
  exact (directional (good P hc i) u w).unique e

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
