import NetSlowCoreBoundaryWindowLowInputRoomGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c T P : ℝ}

theorem oriented_sensor (w : Rest k m E R P T L M S v) (he : 0 < E) (hm : 0 < m)
    (_fac : Cut.factor k ≤ 3) (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) : |six (u-v) i| ≤ 20*T*L := by
  exact full_sensor w he (by intro e; exact (hm.ne' e).elim) hu i hi
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.oriented_sensor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
