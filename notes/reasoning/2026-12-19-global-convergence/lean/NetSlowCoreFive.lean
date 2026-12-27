import NetSlowCorePeak
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut
variable {M : ℝ}

def top (b g d f : ℝ) := b+g+d+f+1

theorem five_bounds (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (x : Species) :
    min b f*mag5 x ≤ normW b g d f 0 x ∧
    normW b g d f 0 x ≤ top b g d f*mag5 x := by
  have p := min_le_left b f
  have u := min_le_right b f
  have m (i : Fin 8) := mul_le_mul_of_nonneg_right p (abs_nonneg (x i))
  have n (i : Fin 8) := mul_le_mul_of_nonneg_right u (abs_nonneg (x i))
  have z (i : Fin 8) (a : ℝ) (h : 0 ≤ a) := mul_nonneg h (abs_nonneg (x i))
  unfold top normW mag5 AllCapture.sum size
  constructor
  · linarith only [m 0,m 1,m 2,n 7,n 6,z 0 (g+d) (by positivity),z 1 g pg.le,
      z 6 (b+g+d+1) (by positivity)]
  linarith only [z 0 (f+1) (by positivity),z 1 (d+f+1) (by positivity),
    z 2 (g+d+f+1) (by positivity),z 7 (b+g+d+1) (by positivity)]

theorem five_row {a y r u : ℝ} (hm : 0 ≤ m)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9)
    (small : k 8*y*(2*f+1) ≤ 1) (one : q ≤ 1) (rem : q ≤ k 8*a+m)
    (z : Species) (hv : 0 ≤ AllCapture.sum b g d f 0
      (major k m a y r u (fun i => |z i|))) :
    q*mag5 z ≤ (b+g+top b g d f)*(k 7*|z 5|) := by
  have eq : AllCapture.sum b g d f 0 (major k m a y r u (fun i => |z i|)) =
      (b+g+top b g d f)*(k 7*|z 5|) -
      (|z 0|+|z 1|+|z 2|+(k 8*a+m)*|z 6|+|z 7|) -
      (1-k 8*y*(2*f+1))*|z 0| - m*(normW b g d f 0 z-|z 6|) := by
    simp [AllCapture.sum,major,top,normW]
    linear_combination -|z 0| * hd - |z 1| * hg - |z 2| * hb - |z 7| * hf
  have p : 0 ≤ normW b g d f 0 z-|z 6| := by
    unfold normW AllCapture.sum
    linarith only [mul_nonneg (add_pos (add_pos pb pg) pd).le (abs_nonneg (z 0)),
      mul_nonneg (add_pos pb pg).le (abs_nonneg (z 1)),mul_nonneg pb.le (abs_nonneg (z 2)),
      mul_nonneg (by positivity : 0 ≤ b+g+d+f) (abs_nonneg (z 6)),
      mul_nonneg pf.le (abs_nonneg (z 7))]
  rw [eq] at hv
  unfold mag5 size
  linarith only [hv,mul_nonneg hm p,mul_nonneg (sub_nonneg.mpr small) (abs_nonneg (z 0)),
    mul_le_mul_of_nonneg_right one (abs_nonneg (z 0)),mul_le_mul_of_nonneg_right one (abs_nonneg (z 1)),
    mul_le_mul_of_nonneg_right one (abs_nonneg (z 2)),mul_le_mul_of_nonneg_right one (abs_nonneg (z 7)),
    mul_le_mul_of_nonneg_right rem (abs_nonneg (z 6))]

#print axioms five_row
end SlowCore
end
end GlobalEnvZ.Crossing.Net
