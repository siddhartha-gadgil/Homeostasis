import NetSlowCoreBoundaryOrbitBlend
import NetSlowCoreBoundaryOrbitTest0
import NetSlowCoreBoundaryOrbitTest1
import NetSlowCoreBoundaryOrbitTest2
import NetSlowCoreBoundaryOrbitTest3
import NetSlowCoreBoundaryOrbitTest4
import NetSlowCoreBoundaryOrbitTest5
import NetSlowCoreBoundaryOrbitTest6
import NetSlowCoreBoundaryOrbitTest7
import NetSlowCoreBoundaryOrbitTest8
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

theorem controls (i : Fin 9) (j : Fin 4) (x : Minor) : floorBound i x ≤ control i j x := by
  fin_cases i <;> fin_cases j
  · exact cert0 x
  · exact cert1 x
  · exact cert2 x
  · exact cert3 x
  · exact cert4 x
  · exact cert5 x
  · exact cert6 x
  · exact cert7 x
  · exact cert8 x
  · exact cert9 x
  · exact cert10 x
  · exact cert11 x
  · exact cert12 x
  · exact cert13 x
  · exact cert14 x
  · exact cert15 x
  · exact cert16 x
  · exact cert17 x
  · exact cert18 x
  · exact cert19 x
  · exact cert20 x
  · exact cert21 x
  · exact cert22 x
  · exact cert23 x
  · exact cert24 x
  · exact cert25 x
  · exact cert26 x
  · exact cert27 x
  · exact cert28 x
  · exact cert29 x
  · exact cert30 x
  · exact cert31 x
  · exact cert32 x
  · exact cert33 x
  · exact cert34 x
  · exact cert35 x

theorem bound {C : ℝ} (hc : C ∈ Icc 1 4) (i : Fin 9) (x : Minor) :
    floorBound i x ≤
      tax i (fun j => sizeQ C j x) - 200*family C i x (compound C 0 0 x) := by
  have a := sub_nonneg.mpr hc.1
  have b := sub_nonneg.mpr hc.2
  have h (j) (r : ℝ) (pr : 0 ≤ r) := mul_le_mul_of_nonneg_left (controls i j x) pr
  have nn : 0 ≤ floorBound i x := by unfold floorBound Hex.mass; split <;> positivity
  have e := mul_nonneg (sq_nonneg (2*C-5)) nn
  linarith only [nn,e,blend i x C,h 0 ((4-C)^3) (by positivity),
    h 1 ((4-C)^2*(C-1)) (by positivity),h 2 ((4-C)*(C-1)^2) (by positivity),
    h 3 ((C-1)^3) (by positivity)]

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
