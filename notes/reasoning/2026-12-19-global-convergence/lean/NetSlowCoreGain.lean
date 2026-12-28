import NetSlowCoreCriterion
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

def deviation (z : Species) := (z 0)^2+(z 1)^2+(z 2)^2+(z 7)^2+(Cut.total z)^2

theorem demand_bound (u v : Species) : demand u v ≤ 4*deviation (u-v) := by
  have e : mobile u-mobile v = mobile (u-v) := by simp [mobile]; ring
  have f : Cut.total u-Cut.total v = Cut.total (u-v) := by simp [Cut.total]; ring
  rw [demand,e,f]
  generalize u-v = z
  unfold deviation mobile
  linarith only [sq_nonneg (z 0-z 1),sq_nonneg (z 2-z 7),
    sq_nonneg (z 0+z 1-(z 2+z 7)),sq_nonneg (Cut.total z)]

theorem deviation_zero (hu : u ∈ pool E R) (hv : v ∈ pool E R)
    (h : deviation (u-v) = 0) (c : (u-v) 5 = 0) : u = v := by
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun hu.2 0
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have r : u 4+u 5+u 6+u 7 = R := congrFun hu.2 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun hv.2 1
  have vanish (a b c d e : ℝ) (h : a^2+b^2+c^2+d^2+e^2 = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
    have l := sq_nonneg a
    have m := sq_nonneg b
    have n := sq_nonneg c
    have p := sq_nonneg d
    have q := sq_nonneg e
    repeat' first | constructor | apply sq_eq_zero_iff.mp; linarith only [h,l,m,n,p,q]
  obtain ⟨a0,a1,a2,a7,a6⟩ := vanish _ _ _ _ _ (show (u-v) 0 ^ 2 + (u-v) 1 ^ 2 +
    (u-v) 2 ^ 2 + (u-v) 7 ^ 2 + (Cut.total (u-v))^2 = 0 from h)
  simp only [Cut.total,Pi.sub_apply] at a0 a1 a2 a6 a7 c
  funext i
  fin_cases i <;> norm_num <;> linarith

theorem twist_eq (eq : velocity k m E R v = 0) (u : Species) :
    let z := u-v
    twist z (velocity k m E R u) =
      k 7*z 5*z 7-k 10*(z 7)^2+k 8*v 0*(Cut.total z)^2+
      k 8*u 6*z 0*Cut.total z-(k 8*v 0+k 9+k 10+2*m)*Cut.total z*z 7 := by
  intro z
  have e : velocity k m E R u = vel k m E R u v := by simp [vel,eq]
  rw [e]
  simp [twist,vel,velocity,envz_field,Cut.total,z]
  ring

#print axioms twist_eq

end
end GlobalEnvZ.Crossing.Net.SlowCore
