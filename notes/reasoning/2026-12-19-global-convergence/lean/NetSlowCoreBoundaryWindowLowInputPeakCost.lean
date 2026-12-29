import NetSlowCoreBoundaryWindowLowInputRegulator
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

theorem side {x y : ℝ} (sg : |s| = 1) (h : |x| ≤ y) :
    -y ≤ s*x ∧ s*x ≤ y := abs_le.mp (by rwa [abs_mul,sg,one_mul])

theorem driving_error (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (hz : u ∈ S) : |drive k*(u 5-v 5)+drive k/k 10*(k 4*(u 2-v 2))| ≤ drive k*(2*η*M) := by
  have gp := (drive_bounds d.hk).1
  have err : |drive k/k 10*(k 4*(u 2-v 2))| ≤ drive k*(η*M) := by
    rw [abs_mul,abs_of_pos (div_pos gp (d.hk 10)),abs_mul,abs_of_pos (d.hk 4)]
    have l : k 4*|u 2-v 2| ≤ η*k 10*M := by
      linarith only [input_bound d.hk (atp d q.all hz),mul_le_mul_of_nonneg_right d.exit q.pos.le]
    linarith only [mul_le_mul_of_nonneg_left l (div_pos gp (d.hk 10)).le,
      congrArg (fun t => t*η*M) (div_mul_cancel₀ (drive k) (d.hk 10).ne')]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos gp]
  linarith only [err,mul_le_mul_of_nonneg_left (q.c u hz) gp.le]

theorem donor_peak_cost (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (hu : u ∈ S) (sg : |s| = 1)
    (eq : donorStock k (velocity k m E R u) = 0) :
    drive k*(s*(u 3-v 3)-2*η*M)+share k*k 5*s*(u 3*u 4-v 3*v 4)+
      m*s*(donorStock k u-donorStock k v) ≤ 0 := by
  have ev : donorStock k (velocity k m E R v) = 0 := by
    rw [show velocity k m E R v = 0 from funext d.ref.hp.2]
    simp [donorStock]
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  rw [donor_rate d.hk te] at eq
  rw [donor_rate d.hk tv] at ev
  linarith only [congrArg (fun t => s*t) eq,congrArg (fun t => s*t) ev,
    (side sg (driving_error d q hu)).1]

theorem regulator_peak_cost (d : Assumptions k m E R η S v) (q : PairBounds k η M S v)
    (hu : u ∈ S) (sg : |s| = 1) (ha : a ∈ Icc (0:ℝ) 1) (link : a*Growth.Y k = v 6)
    (eq : regulator k a (velocity k m E R u) = 0) (large : 10*η*M ≤ s*(v 4-u 4)) :
    0 ≤ drive k*(a*(s*(u 3-v 3))+2*η*M)+share k*k 5*s*(u 3*u 4-v 3*v 4) := by
  have ev : regulator k a (velocity k m E R v) = 0 := by
    rw [show velocity k m E R v = 0 from funext d.ref.hp.2]
    simp [regulator,receive,Critical.W,donorStock]
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  have tr : u 4+u 5+u 6+u 7 = R := congrFun (d.core.totals _ hu) 1
  have ts : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
  rw [regulator_rate d.hk te,link] at eq
  rw [regulator_rate d.hk tv,link] at ev
  have b : 0 ≤ s*(u 6-v 6) := by
    linarith only [large,congrArg (fun t => s*t) (tr.trans ts.symm),
      (side sg (q.c u hu)).2,(side sg (q.h u hu)).2,mul_pos d.ep q.pos]
  have l : 0 ≤ s*(regulator k a v-regulator k a u) := by
    linarith only [large,(side sg (regulator_error d q ha hu)).2]
  have w := tiny_mul ha (driving_error d q hu)
  linarith only [congrArg (fun t => s*t) eq,congrArg (fun t => s*t) ev,(side sg w).2,
    mul_nonneg (mul_nonneg (Critical.coeff d.hk).2.2.2.le (d.core.nonneg _ hu 0)) b,
    mul_nonneg d.hm l]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.regulator_peak_cost
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
