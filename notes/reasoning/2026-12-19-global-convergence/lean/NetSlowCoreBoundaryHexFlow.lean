import NetSlowCoreBoundaryHexReset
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
namespace Hex

def reduced (C A Y : ℝ) (v : Six) : Six := ![
  (-2-Y)*v 0-v 1-v 2-A*v 3+v 4,
  -C*v 0+(-C-2)*v 1-C*v 2-C*v 4,
  v 1-v 2+v 5,
  -Y*v 0+v 2-A*v 3+v 4-v 5,
  Y*v 0+A*v 3-2*v 4,
  v 1+v 2-v 5]

theorem reduce (C b K A Y : ℝ) (v : Species) (h : envzCons v = 0) :
    coord (Binding.linear (Wide.rates C b K) v + Y • v 0 • (Binding.H-Binding.A) +
      A • v 6 • (Binding.H-Binding.A)) = reduced C A Y (coord v) := by
  have a : v 0+v 1+v 2+v 3+v 5+v 7 = 0 := congrFun h 0
  have d : v 4+v 5+v 6+v 7 = 0 := congrFun h 1
  have ez : v 1 = -v 0-v 2-v 3-v 5-v 7 := by linarith
  have er : v 4 = -v 5-v 6-v 7 := by linarith
  ext i
  fin_cases i <;> simp [coord,reduced,Binding.linear,Wide.rates,Binding.A,Binding.T,Binding.Z,
    Binding.C,Binding.U,Binding.H,smul_eq_mul,ez,er] <;> ring

set_option maxHeartbeats 3500000 in
theorem compound_eq (C A Y : ℝ) (f v : Six) :
    wedge (reduced C A Y f) v + wedge f (reduced C A Y v) = compound C A Y (wedge f v) := by
  ext i
  fin_cases i <;> simp [compound,wedge,reduced] <;> ring

theorem evolution (C b K A Y : ℝ) {u : Pair} (h : freePair u) :
    let w := slow (Wide.rates C b K) A Y u
    wedge (coord w.1) (coord u.2) + wedge (coord u.1) (coord w.2) =
      compound C A Y (minors u) := by
  simp only [slow,both,impulse,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    reduce C b K A Y _ h.1.1,reduce C b K A Y _ h.2.1,minors,compound_eq]

end Hex
end Rim
#print axioms Rim.Hex.evolution
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
