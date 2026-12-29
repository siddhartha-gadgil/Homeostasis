import NetSlowCoreBoundaryWindowLowInputBranch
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

structure Joint (k : Nine.Rates) (E R ε : ℝ) : Prop where
  pos : 0 < ε
  one : ε ≤ 1
  room : (1+ε/50)*Growth.Y k+ε*E ≤ R
  load : ratio k ≤ ε/100
  capture : 100*k 2 ≤ ε*k 0
  weak : 100*k 8*R ≤ ε*(k 9+k 10)
  bound : 20000*ratio k*k 0 ≤ ε^2*k 7
  loss : 400000*ratio k*k 0*(k 6+k 7) ≤ ε^3*k 7*k 5*E

def test (k : Nine.Rates) (ε : ℝ) (x : Species) :=
  Critical.W k x - ε/100*Mobile.carry k 1 x

theorem test_peak (d : Assumptions k m E R η S v) (hu : u ∈ S) :
    ∃ z ∈ S, test k ε (velocity k m E R z) = 0 ∧ test k ε z ≤ test k ε u := by
  obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous (test k ε) by unfold test Critical.W Mobile.carry; fun_prop).continuousOn
  refine ⟨z,hz,?_,mx hu⟩
  obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
  have loc : IsLocalMin (fun t => test k ε (f t)) 0 := by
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
  have e := loc.hasDerivAt_eq_zero ((W_deriv (k := k) f _ 0 (hasDerivAt_pi.mp (df 0))).sub
    (a.const_mul (ε/100)))
  rw [hf] at e
  exact e

theorem light (d : Assumptions k m E R η S v) (g : Joint k E R ε) (hu : u ∈ S) :
    100*u 7 ≤ ε*E := by
  obtain ⟨z,hz,mx,eq⟩ := component_peak 7 d.core hu
  have n := d.core.nonneg z hz
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (d.core.totals _ hz) 1
  have a : z 0 ≤ E := by linarith only [te,n 1,n 2,n 3,n 5,n 7]
  have b : z 6 ≤ R := by linarith only [tr,n 4,n 5,n 7]
  have p := add_pos (d.hk 9) (d.hk 10)
  apply le_of_mul_le_mul_left _ p
  simp [velocity,envz_field] at eq
  linarith only [eq,mul_nonneg d.hm (n 7),mul_le_mul_of_nonneg_left (mx u hu) p.le,
    mul_le_mul_of_nonneg_left b (mul_nonneg (d.hk 8).le (n 0)),
    mul_le_mul_of_nonneg_right g.weak (n 0),mul_le_mul_of_nonneg_left a (mul_pos g.pos p).le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.light
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
