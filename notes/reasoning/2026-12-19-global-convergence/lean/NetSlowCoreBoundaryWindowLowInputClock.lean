import NetSlowCoreThinClosed
import NetSlowCoreBoundaryWindowLowInputDirectedFloor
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

def holdTime (k : Nine.Rates) := k 1/k 0/input k
def transit (k : Nine.Rates) := delayT k+delayZ k

structure Clock (k : Nine.Rates) (P T : ℝ) : Prop where
  pos : ∀ i, 0 < k i
  pp : 0 < P
  pt : 0 < T
  adp : k 0*P = k 1*(1/input k)
  atp : k 2*(1/input k) = 1+k 3*(1/k 4)
  total : T = P+1/input k+1/k 4
  delay : T = transit k
  exit : 1000 ≤ k 10*P

theorem clock_read (hk : ∀ i, 0 < k i) (ex : 1000 ≤ k 10*holdTime k) :
    Clock k (holdTime k) (transit k) := by
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have p : 0 < input k := div_pos (mul_pos c f) (add_pos d f)
  obtain ⟨_,z,t⟩ := delay_pos hk
  refine ⟨hk,div_pos (div_pos b a) p,add_pos t z,?_,?_,?_,rfl,ex⟩
  · unfold holdTime
    field_simp
  · unfold input
    field_simp
    ring
  unfold transit holdTime delayT delayZ delayA input
  field_simp
  ring
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.clock_read
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
