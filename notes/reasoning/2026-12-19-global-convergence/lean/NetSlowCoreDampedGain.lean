import NetSlowCoreDampedPeak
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


set_option maxHeartbeats 2200000 in
theorem damped_gain (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (nu : ∀ i, 0 ≤ u i)
    (pm : 0 < M) (pd : 0 < d) (sd : d ≤ 1)
    (big : 3*(k 9+k 10) ≤ d^2*k 8*v 0)
    (bd : mag5 (u-v) ≤ M) (fl : k 7*|(u-v) 5| ≤ ε*M)
    (cost : ε+k 9+k 8*v 6 ≤ C*(k 9+k 10))
    (clip : p = min 2 (v 0/M)) (hr : r*(k 9+k 10) = d) :
    let w := point5 M (u-v)
    (w 0+p)*(w 6)+(w 0+p)*(w 6)^2/2+r*w 6*vel k m E R u v 6/M ≤ (2+C)*d := by
  intro w
  have a : (u-v) 0 = M*w 0 := (mul_div_cancel₀ _ pm.ne').symm
  have y : (u-v) 6 = M*w 6 := (mul_div_cancel₀ _ pm.ne').symm
  have mem := point_mem pm bd
  have ba : |w 0| ≤ 1 := abs_le.mpr ⟨mem.1 0,mem.2 0⟩
  have by' : |w 6| ≤ 1 := abs_le.mpr ⟨mem.1 6,mem.2 6⟩
  have hh := (mag_rows _ bd).2.2.2.1
  have h8 := hk 8
  have h9 := hk 9
  have b := add_pos h9 (hk 10)
  have pa := hp.1 0
  have py := mul_pos h8 (hp.1 6)
  have eq : v 0+M*w 0 = u 0 := by rw [← a,Pi.sub_apply]; ring
  obtain ⟨lo,_,cmp⟩ := clipped_sensor pm pa (abs_le.mp ba).1 (abs_le.mp ba).2
    ((nu 0).trans eq.ge) clip
  rw [eq] at cmp
  have gain : (k 9+k 10)*(w 0+p) ≤ d*k 8*u 0 := by
    have z := mul_nonneg (mul_pos h8 pa).le lo
    linarith only [mul_le_mul_of_nonneg_left (show d^2 ≤ d by nlinarith) z,
      mul_le_mul_of_nonneg_right big lo,mul_le_mul_of_nonneg_left cmp (mul_pos pd h8).le]
  have force : |k 7*(u-v) 5+k 9*(u-v) 7-k 8*v 6*(u-v) 0| ≤ C*(k 9+k 10)*M := by
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_of_pos (hk 7),abs_mul,abs_of_pos h9,abs_mul,abs_of_pos py]
    linarith only [fl,mul_le_mul_of_nonneg_left hh h9.le,
      mul_le_mul_of_nonneg_left (mag_rows _ bd).1 py.le,mul_le_mul_of_nonneg_right cost pm.le]
  have err := mul_le_mul by' force (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at err
  have row := damped_row (E := E) (R := R) hk hm pa (nu 0) pm pd big a y ba clip
  apply le_of_mul_le_mul_right _ pm
  rw [add_mul,div_mul_cancel₀ _ pm.ne']
  apply le_of_mul_le_mul_left _ b
  linarith only [row,mul_le_mul_of_nonneg_left ((le_abs_self _).trans err) pd.le,
    mul_le_mul_of_nonneg_right gain (mul_nonneg (sq_nonneg (w 6)) pm.le),
    congrArg (fun q => q*w 6*vel k m E R u v 6) hr,mul_pos (mul_pos b pm) pd]

#print axioms damped_gain

end
end GlobalEnvZ.Crossing.Net.SlowCore
