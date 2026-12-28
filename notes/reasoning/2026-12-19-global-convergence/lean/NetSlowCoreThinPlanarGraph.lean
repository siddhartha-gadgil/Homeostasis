import NetSlowCoreThinPlanar
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


theorem planar_graph (hs : Core k m E R S) (hm : 0 ≤ m) (pp : 1 ≤ P)
    (pq : 0 < q) (pt : 0 < t)
    (force : ∀ x ∈ S, ∀ y ∈ S, ConeForces (coneWeights P) 0 t t m q (x-y) (vel k m E R x y)) :
    PlaneBound S (7*coneTop P*t) := by
  intro x hx y hy
  have pr (j) := zero_lt_one.trans_le (cone_weights pp j).1
  let D := t*(|Cut.total x-Cut.total y|+|x 5-y 5|)
  have dn : 0 ≤ D := by unfold D; positivity
  have bd (j) : |coneRow 0 (x-y) j| ≤ coneWeights P j*D := by
    have b := cone_projection hs hm pq pr force hx hy j
    unfold coneGap at b
    rw [Cut.total_sub,Pi.sub_apply] at b
    rw [mul_comm,← div_le_iff₀ (pr j),← sq_le_sq₀ (div_nonneg (abs_nonneg _) (pr j).le)
      dn,div_pow,sq_abs,← div_pow]
    unfold D
    rw [mul_pow,add_sq,sq_abs,sq_abs]
    linarith only [b,mul_nonneg (sq_nonneg t)
      (mul_nonneg (abs_nonneg (Cut.total x-Cut.total y)) (abs_nonneg (x 5-y 5)))]
  rw [mul_assoc (7*coneTop P)]
  exact cone_size pp dn bd

#print axioms planar_graph
end
end GlobalEnvZ.Crossing.Net.SlowCore
