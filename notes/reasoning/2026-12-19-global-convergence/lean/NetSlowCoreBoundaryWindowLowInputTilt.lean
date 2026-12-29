import NetSlowCoreBoundaryWindowLowInputRange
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

variable {ε U : ℝ}

structure Narrow (k : Nine.Rates) (E R ε : ℝ) : Prop where
  pos : 0 < ε
  one : ε ≤ 1
  room : 102*Growth.Y k+ε^2*E ≤ ε*R
  load : ratio k ≤ ε/100
  capture : 200*k 2 ≤ ε*k 0
  weak : 200*k 2*(R+E) ≤ ε*E*k 10
  drain : ratio k*k 0 ≤ ε^2*k 10/800
  bound : 20000*ratio k*k 0 ≤ ε^2*k 7
  loss : 400000*ratio k*k 0*(k 6+k 7) ≤ ε^3*k 7*k 5*E

def tilted (k : Nine.Rates) (ε : ℝ) (x : Species) :=
  Critical.W k x - ε/100*Mobile.carry k 1 x - (1-ε/100)*β k*x 7

theorem tilted_peak (d : Assumptions k m E R η S v) (hu : u ∈ S) :
    ∃ z ∈ S, tilted k ε (velocity k m E R z) = 0 ∧ tilted k ε z ≤ tilted k ε u := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous (tilted k ε) by unfold tilted Critical.W Mobile.carry; fun_prop).continuousOn
  refine ⟨z,hz,?_,mx hu⟩
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMin (fun t => tilted k ε (f t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hf]
    exact mx (mem t)
  have j (i) := hasDerivAt_pi.mp (df 0) i
  have a : HasDerivAt (fun t => Mobile.carry k 1 (f t))
      (Mobile.carry k 1 (velocity k m E R (f 0))) 0 :=
    (((j 3).add ((j 5).const_mul (1-1*(k 7/(10*(k 6+k 7)))))).add
      ((j 2).const_mul (2*(1-τ k)+2*ratio k))).add ((j 1).const_mul (2*ratio k))
  have e := loc.hasDerivAt_eq_zero (((W_deriv (k := k) f _ 0 (hasDerivAt_pi.mp (df 0))).sub
    (a.const_mul (ε/100))).sub ((j 7).const_mul ((1-ε/100)*β k)))
  rw [hf] at e
  exact e

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.tilted_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
