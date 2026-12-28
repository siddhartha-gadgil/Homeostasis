import NetSlowCoreAxisSensorRows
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}
variable {ι : ℝ}
variable {ν X : ℝ}

theorem sensor_drop_h (pm : 0 ≤ m) (p : 0 < L) (n : 0 ≤ a) (pn : 0 ≤ N)
    (lo : 16*d ≤ L) (gain : a*ν ≤ L/2) (input : N*U ≤ L/16)
    (h : 1/4 < H) (x : X ≤ (1+ν)*H) :
    a*(X-H)- (L+m)*H+N*(U-H) < -d := by
  have ph : 0 < H := by linarith
  linarith only [mul_le_mul_of_nonneg_left x n,mul_le_mul_of_nonneg_right gain ph.le,
    input,mul_nonneg pm ph.le,mul_nonneg pn ph.le,mul_lt_mul_of_pos_left h p,lo]

theorem sensor_drop_x (pm : 0 ≤ m) (p : 0 < A) (n : 0 ≤ B) (pv : 0 < ν)
    (lo : 16*d ≤ A*ν) (small : ν ≤ 1) (pd : 0 < d)
    (big : 1/4 < X/(1+ν)) (h : H ≤ X/(1+ν)) (t : T ≤ X/(1+ν)) (z : Z ≤ ν/4) :
    (A*(H-X)+B*(T+Z-X)-m*X)/(1+ν) < -d := by
  let r := X/(1+ν)
  change 1/4 < r at big
  change H ≤ r at h
  change T ≤ r at t
  have eq : X = (1+ν)*r := (mul_div_cancel₀ _ (by positivity : 1+ν ≠ 0)).symm
  have u : T+Z-X ≤ 0 := by linarith only [t,z,eq,mul_lt_mul_of_pos_left big pv]
  have px : 0 < X := by linarith only [eq,big,mul_lt_mul_of_pos_left big pv,pv]
  have y : H-X ≤ -ν*r := by linarith only [h,eq]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left y p.le,mul_nonpos_of_nonneg_of_nonpos n u,
    mul_nonneg pm px.le,mul_lt_mul_of_pos_left big (mul_pos p pv),
    mul_le_mul_of_nonneg_left small pd.le,lo,pd]

theorem sensor_drop_t (pm : 0 ≤ m) (p : 0 < C) (pf : 0 < f) (pv : 0 < ν)
    (lo : 16*d ≤ f) (gain : 2*ν*C ≤ D)
    (big : 1/4 < T) (x : X ≤ (1+ν)*T) (z : -ν/4 ≤ Z) :
    C*(X-Z-T)-(D+f+m)*T < -d := by
  have pt : 0 < T := by linarith
  have b : X-Z-T ≤ 2*ν*T := by linarith only [x,z,mul_lt_mul_of_pos_left big pv]
  linarith only [mul_le_mul_of_nonneg_left b p.le,mul_le_mul_of_nonneg_right gain pt.le,
    mul_lt_mul_of_pos_left big pf,mul_nonneg pm pt.le,lo,pf]

#print axioms sensor_drop_h
#print axioms sensor_drop_x
#print axioms sensor_drop_t
end
end GlobalEnvZ.Crossing.Net.SlowCore
