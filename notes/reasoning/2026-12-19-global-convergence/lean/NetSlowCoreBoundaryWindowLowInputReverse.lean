import NetSlowCoreBoundaryWindowLowInputForward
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

variable {σ : ℝ}

theorem reverse_peak (d : Assumptions k m E R η S v) (q : Dual k m M η σ S v)
    (hu : u ∈ S) : ∃ z ∈ S, |donorStock k u-donorStock k v| ≤ fraction k*|z 2-v 2|+8*η*M := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F:=donorStock k)
    (by unfold donorStock; fun_prop) (fun _ _ h => donor_deriv h) v
  refine ⟨z,hz,lim.trans ?_⟩
  have ev : donorStock k (velocity k m E R v) = 0 := by
    rw [show velocity k m E R v = 0 from funext d.ref.hp.2]
    simp [donorStock]
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  rw [donor_rate d.hk te] at eq
  rw [donor_rate d.hk tv] at ev
  have j := mul_pos (div_pos (d.hk 7) (add_pos (d.hk 6) (d.hk 7))) (d.hk 5)
  change 0 < share k*k 5 at j
  have a := mul_pos j (d.ref.hp.1 4)
  have t := tiny_mul (show share k*k 5*z 3 ∈ Icc (0:ℝ) (η*(share k*k 5*v 4+drive k+m))
    from ⟨mul_nonneg j.le (d.core.nonneg _ hz 3),q.small z hz⟩) (q.all z hz 4)
  have c := dual_error d.hk q hz
  have gp := (drive_bounds d.hk).1
  have err : |drive k/k 10*(k 4*(z 2-v 2))| ≤ drive k*(η*M) := by
    rw [abs_mul,abs_of_pos (div_pos gp (d.hk 10)),abs_mul,abs_of_pos (d.hk 4)]
    have l : k 4*|z 2-v 2| ≤ η*k 10*M := by
      linarith only [input_bound d.hk (atp d q.all hz),mul_le_mul_of_nonneg_right d.exit q.pos.le]
    linarith only [mul_le_mul_of_nonneg_left l (div_pos gp (d.hk 10)).le,
      congrArg (fun t => t*η*M) (div_mul_cancel₀ (drive k) (d.hk 10).ne')]
  have fp := (drive_bounds d.hk).2.2.2.1.1
  have b : |fraction k*(z 2-v 2)| ≤ fraction k*|z 2-v 2| := by rw [abs_mul,abs_of_nonneg fp]
  have p := mul_pos (mul_pos a d.ep) q.pos
  have em := mul_pos d.ep q.pos
  by_cases large : η*M ≤ |donorStock k z-donorStock k v|
  swap
  · linarith only [large,em,mul_nonneg fp (abs_nonneg (z 2-v 2))]
  rcases le_total 0 (donorStock k z-donorStock k v) with h|h
  · rw [abs_of_nonneg h] at large ⊢
    have f : z 3-v 3 ≤ 3*η*M := by
      apply le_of_mul_le_mul_left _ (add_pos gp a)
      linarith only [eq,ev,p,mul_le_mul_of_nonneg_left large d.hm,(abs_le.mp t).1,
        mul_le_mul_of_nonneg_left (abs_le.mp (q.c z hz)).1 gp.le,
        (abs_le.mp err).1]
    linarith only [f,abs_le.mp c.1,abs_le.mp c.2,abs_le.mp b]
  rw [abs_of_nonpos h] at large ⊢
  have f : -(3*η*M) ≤ z 3-v 3 := by
    apply le_of_mul_le_mul_left _ (add_pos gp a)
    linarith only [eq,ev,p,mul_le_mul_of_nonneg_left large d.hm,(abs_le.mp t).2,
      mul_le_mul_of_nonneg_left (abs_le.mp (q.c z hz)).2 gp.le,
      (abs_le.mp err).2]
  linarith only [f,abs_le.mp c.1,abs_le.mp c.2,abs_le.mp b]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.reverse_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
