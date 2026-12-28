import NetSlowCoreAxisLogFree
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

def taper (T t : ℝ) := (1-(t/T)^2)^2
def taperRate (T t : ℝ) := -4*(t/T)*(1-(t/T)^2)/T

theorem taper_deriv (T t : ℝ) : HasDerivAt (taper T) (taperRate T t) t := by
  have d := (((((hasDerivAt_id' t).div_const T).pow 2).const_sub 1).pow 2)
  convert d using 1
  · rfl
  simp only [taperRate,Pi.pow_apply]
  ring

theorem taper_bounds (pt : 0 < T) (ht : t ∈ Icc (-T) T) :
    0 ≤ taper T t ∧ taper T t ≤ 1 ∧ |taperRate T t| ≤ 4/T := by
  have b : |t/T| ≤ 1 := by
    rw [abs_div,abs_of_pos pt,div_le_iff₀ pt,one_mul]
    exact abs_le.mpr ht
  have c : (t/T)^2 ≤ 1 := by simpa using sq_le_sq.mpr (b.trans (le_abs_self 1))
  have h := sub_nonneg.mpr c
  have l := sub_le_self (1:ℝ) (sq_nonneg (t/T))
  refine ⟨sq_nonneg _,(sq_le_one_iff_abs_le_one _).mpr ((abs_of_nonneg h).le.trans l),?_⟩
  unfold taperRate
  rw [abs_div,abs_of_pos pt,abs_mul,abs_mul,abs_neg,abs_of_nonneg h,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (by positivity) l).trans
    (mul_le_of_le_one_right (by norm_num) b)) pt.le

def taperRows (T : ℝ) (F : ℝ → Copy.Rows) (t : ℝ) (i : Copy.Row) :=
  1+taper T t*(F t i-1)
def taperVelocity (T : ℝ) (F G : ℝ → Copy.Rows) (t : ℝ) (i : Copy.Row) :=
  taperRate T t*(F t i-1)+taper T t*G t i

theorem taper_flat {F G : ℝ → Copy.Rows} (pt : 0 < T) (h : t = -T ∨ t = T)
    (i : Copy.Row) : taperVelocity T F G t i = 0 := by
  rcases h with rfl|rfl <;> norm_num [taperVelocity,taper,taperRate,neg_div,pt.ne']

#print axioms taper_deriv
#print axioms taper_bounds
#print axioms taper_flat
end
end GlobalEnvZ.Crossing.Net.SlowCore
