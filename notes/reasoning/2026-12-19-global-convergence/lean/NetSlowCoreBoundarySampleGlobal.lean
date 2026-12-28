import NetSlowCoreBoundarySampleSquares
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
namespace Sample

theorem sample_global (hm : 0 ≤ m) (he : 0 < E) (eb : E ≤ 1/5)
    (lo : 2 ≤ R-E) (hi : R ≤ 8) : Cut.ClassGlobal rates m E R := by
  have hk : ∀ i, 0 < rates i := by intro i; fin_cases i <;> norm_num [rates]
  have par : legal (rates,m,E,R) := ⟨hk,hm,he,by linarith⟩
  have cap : ceilingY rates (1/5) ≤ 7/5 := by
    norm_num [ceilingY,Cut.factor,ratio,Critical.β,Growth.Y,envzACRValue,rates]
  have above : Growth.Y rates < R := by
    norm_num [Growth.Y,envzACRValue,rates]
    linarith
  suffices h : safe (rates,m,E,R) from h par (fun _ => above)
  apply twelve_modes metric par definite eb lo hi hm cap
  intro a ha i hi j hj
  exact pass a.1 a.2 i j (vertices a ha i hi j hj)

end Sample
end Rim
#print axioms Rim.Sample.sample_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
