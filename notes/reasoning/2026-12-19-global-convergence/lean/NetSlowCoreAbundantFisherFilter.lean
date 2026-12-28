import NetSlowCoreAbundantFisherScalar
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace Fisher
variable {u ρ : ℝ}

def info (z r : ℝ) := r^2/z

theorem entropy_deriv (p : 0 < z) : HasDerivAt entropy (Real.log z) z := by
  have d := hasDerivAt_id' z
  convert (((d.mul (d.log p.ne')).sub d).add_const 1) using 1
  all_goals try rfl
  field_simp
  ring

theorem info_deriv {z r : ℝ → ℝ} (p : 0 < z t) (dz : HasDerivAt z a t)
    (dr : HasDerivAt r b t) :
    HasDerivAt (fun s => info (z s) (r s)) ((2*b-a*(r t/z t))*(r t/z t)) t := by
  convert (dr.pow 2).div dz p.ne' using 1
  all_goals try rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem filter_cost (p : 0 < z) (hu : 0 < u) (ρ r : ℝ) :
    info z (ρ*z*(u-1)) ≤ 3*ρ^2*(z*entropy u) + z*r^2/(2*u) +
      ρ*(ρ*z*(u-1)*correct u + z*(slope u*r)) := by
  unfold info
  rw [show (ρ*z*(u-1))^2/z = z*(ρ^2*(u-1)^2) by field_simp]
  apply (mul_le_mul_of_nonneg_left (filter_bound hu ρ r) p.le).trans
  exact le_of_eq (by ring)

theorem entropy_gap (p : 0 < z) (hu : 0 < u) :
    entropy (z*u)-entropy z-z*(u-1)*Real.log z = z*entropy u := by
  unfold entropy
  rw [Real.log_mul p.ne' hu.ne']
  ring

theorem info_gap (p : 0 < z) (hu : 0 < u) (ρ r : ℝ) :
    let a := ρ*z*(u-1)
    let b := a*u+z*r
    info (z*u) b-info z a-(2*(b-a)-(z*u-z)*(a/z))*(a/z) = z*r^2/u := by
  dsimp only [info]
  field_simp
  ring

theorem filter_estimate (p : 0 < z) (hu : 0 < u) (ρ r : ℝ) :
    let a := ρ*z*(u-1)
    let b := a*u+z*r
    info z a ≤
      3*ρ^2*(entropy (z*u)-entropy z-z*(u-1)*Real.log z) +
      (info (z*u) b-info z a-(2*(b-a)-(z*u-z)*(a/z))*(a/z))/2 +
      ρ*(a*correct u+z*(slope u*r)) := by
  dsimp only
  have e := info_gap p hu ρ r
  dsimp only at e
  rw [e,entropy_gap p hu]
  apply (filter_cost p hu ρ r).trans
  exact le_of_eq (by ring)

end Fisher
#print axioms Fisher.filter_estimate
#print axioms Fisher.filter_cost
#print axioms Fisher.info_gap
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
