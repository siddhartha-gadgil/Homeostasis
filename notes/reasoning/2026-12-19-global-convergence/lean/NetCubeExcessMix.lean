import NetCubeExcessRaise
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

def mix (a : ℝ) (q w : Coeff) : Coeff :=
  ⟨a*q.a+(1-a)*w.a,
    a*q.b+(1-a)*w.b,
    a*q.d+(1-a)*w.d,
    a*q.e+(1-a)*w.e,
    a*q.f+(1-a)*w.f,
    a*q.g+(1-a)*w.g,
    a*q.h+(1-a)*w.h,
    a*q.i+(1-a)*w.i,
    a*q.j+(1-a)*w.j,
    a*q.w+(1-a)*w.w,
    a*q.t+(1-a)*w.t,
    a*q.u+(1-a)*w.u,
    a*q.v+(1-a)*w.v,
    a*q.n+(1-a)*w.n,
    a*q.s+(1-a)*w.s⟩

def price (p : Species) (l d i n m o b : ℝ) :=
  mix (1/(1+extra p m o b)) (weightsAt p l d i n) (tailWeights l)

theorem mix_rule (a : ℝ) (q w : Coeff) (d i n : ℝ) (v u : Vec) :
    pairing (charge (mix a q w) d i n v) u =
    a*pairing (charge q d i n v) u + (1-a)*pairing (charge w d i n v) u := by
  simp [pairing,charge,mix]
  ring


end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
