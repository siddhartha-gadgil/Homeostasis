import NetSlowCoreBoundaryWindowLowInputAbundance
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

def units (k : Nine.Rates) (a d : ℝ) : Nine.Rates :=
  fun i => if i = 5 ∨ i = 8 then d*k i/a else d*k i

theorem units_pos (hk : ∀ i, 0 < k i) (ap : 0 < a) (dp : 0 < d) (i) :
    0 < units k a d i := by
  unfold units
  split
  · exact div_pos (mul_pos dp (hk i)) ap
  exact mul_pos dp (hk i)

theorem velocity_units (ap : 0 < a) :
    velocity (units k a d) (d*m) (a*E) (a*R) (a • x) = a • d • velocity k m E R x := by
  funext i
  fin_cases i <;> norm_num [velocity,units,envz_field] <;> field_simp

def speed (a d : ℝ) (y : ℝ → Species) (t : ℝ) := a • y (d*t)

theorem speed_deriv (ap : 0 < a) (dp : 0 < d) {y : ℝ → Species}
    (dy : ∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (speed a d y)
      (velocity (units k a d) (d*m) (a*E) (a*R) (speed a d y t)) t := by
  unfold speed
  rw [velocity_units ap]
  have f := (dy (d*t) (mul_nonneg dp.le ht)).scomp t ((hasDerivAt_id' t).const_mul d)
  simpa only [mul_one,Function.comp_def] using! f.const_smul a

theorem totals_units (tx : envzCons x = ![E,R]) :
    envzCons (a • x) = ![a*E,a*R] := by
  rw [map_smul,tx]
  funext i
  fin_cases i <;> rfl

theorem start_units (ap : 0 < a) (dp : 0 < d) (ax : Sensor.admissible m E R x) :
    Sensor.admissible (d*m) (a*E) (a*R) (a • x) := by
  refine ⟨fun i => mul_nonneg ap.le (ax.1 i),?_⟩
  intro e
  obtain ⟨t,b⟩ := ax.2 ((mul_eq_zero.mp e).resolve_left dp.ne')
  exact ⟨totals_units t,b.imp (fun l => mul_lt_mul_of_pos_left l ap)
    (fun l => mul_lt_mul_of_pos_left l ap)⟩

theorem distance_units (ap : 0 < a) :
    dist (a • x) (a • v) = a*dist x v := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ap,dist_eq_norm]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.speed_deriv
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
