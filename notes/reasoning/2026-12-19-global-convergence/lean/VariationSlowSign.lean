import VariationRemoval
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

theorem alternatives (x y : ℝ) : sign x = sign y ∨ sign x = -sign y := by
  unfold sign
  split_ifs <;> norm_num

theorem abs_signed (x y : ℝ) : |sign x*y| = |y| := by
  unfold sign
  split <;> simp

theorem trouble {x y z w t δ A B C D F b α L m : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hf : 0 < F)
    (hm : 0 < m) (bp : 0 < b) (ap : 0 < α) (al : α ≤ 1)
    (size : 2 * |y| ≤ L)
    (bound : (1-α)*C < D+F+m)
    (sum : y+z+w+t = -α*x) (eq : δ = -(A+B)*x+C*y) (dep : α*δ = b*w)
    (sy : sign y = sign x) (st : sign t = sign x)
    (big : 0 < sign x * δ) :
    (2-α)*sign x*δ - b*|w| + D*((sign z-sign y)*y) +
      F*((sign y-sign z)*z) < m*L := by
  have dy : 0 < |y| := by
    have e : sign x*δ = -(A+B)*|x| + C*|y| := by
      rw [eq,← signed x,← signed y,sy]; ring
    nlinarith [mul_nonneg (add_pos ha hb).le (abs_nonneg x),abs_nonneg y]
  have ww : 0 < sign x*w := by
    apply pos_of_mul_pos_right _ bp.le
    rw [mul_left_comm,← dep,mul_left_comm]
    exact mul_pos ap big
  have sz : sign z = -sign x := by
    rcases alternatives z x with a|a
    · have h := congrArg (fun v => sign x*v) sum
      simp only [mul_add] at h
      linarith [congrArg (fun v => α*v) (signed x),
        show sign x*y = |y| by rw [← sy,signed],
        show sign x*z = |z| by rw [← a,signed],
        show sign x*t = |t| by rw [← st,signed],
        abs_nonneg z,abs_nonneg t,mul_nonneg ap.le (abs_nonneg x)]
    exact a
  have yz : |y| ≤ |z| := by
    have h := congrArg (fun v => sign x*v) sum
    simp only [mul_add] at h
    have b := signed z
    rw [sz] at b
    have u : sign x*y = |y| := by rw [← sy,signed]
    have v : sign x*t = |t| := by rw [← st,signed]
    have c := congrArg (fun a => α*a) (signed x)
    linarith [abs_nonneg t,mul_nonneg ap.le (abs_nonneg x)]
  have sy' : sign x*y = |y| := by rw [← sy,signed]
  have sz' : sign x*z = -|z| := by rw [← signed z,sz]; ring
  have de : sign x*δ ≤ C*|y| := by
    rw [eq]
    linarith [congrArg (fun a => C*a) sy',mul_nonneg (add_pos ha hb).le (show 0 ≤ sign x*x by rw [signed]; exact abs_nonneg _)]
  have pay : α*(sign x*δ) ≤ b*|w| := by
    rw [mul_left_comm,dep,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (upper _ _) bp.le
  rw [sz,sy]
  linarith only [pay,mul_le_mul_of_nonneg_left de (sub_nonneg.mpr al),
    mul_lt_mul_of_pos_right bound dy,mul_le_mul_of_nonneg_left size hm.le,
    mul_le_mul_of_nonneg_left yz hf.le,congrArg (fun a => D*a) sy',congrArg (fun a => F*a) sz']

#print axioms trouble

set_option maxHeartbeats 600000 in
theorem signed_bound {x y z w t δ A B C D F b α L m : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (hf : 0 < F)
    (hm : 0 < m) (bp : 0 < b) (ap : 0 < α) (al : α ≤ 1)
    (pos : 0 < L) (size : 2 * |y| ≤ L)
    (bound : (1-α)*C < D+F+m)
    (sum : y+z+w+t = -α*x) (eq : δ = -(A+B)*x+C*y) (dep : α*δ = b*w) :
    (2-α)*sign x*δ + (sign t-sign y)*(A*x+δ) - b*|w| +
      D*((sign z-sign y)*y) + F*((sign y-sign z)*z) < m*L := by
  have alt : -(α*(sign x*δ)) ≤ b*|w| := by
    rw [mul_left_comm,dep,mul_left_comm,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by simpa using upper x (-w)) bp.le
  have ax := mul_nonneg ha.le (show 0 ≤ sign x*x by rw [signed]; exact abs_nonneg _)
  have ba := flux hd.le y z
  have bb := flux hf.le z y
  have bpw := mul_nonneg bp.le (abs_nonneg w)
  have ml := mul_pos hm pos
  rcases alternatives y x with sy|sy
  · rcases alternatives t x with st|st
    · rw [show sign t-sign y = 0 by rw [sy,st,sub_self],zero_mul,add_zero]
      rcases lt_or_ge 0 (sign x*δ) with big|small
      · exact trouble ha hb hc hf hm bp ap al size bound sum eq dep sy st big
      linarith only [ba,bb,bpw,ml,mul_nonpos_of_nonneg_of_nonpos (by linarith only [al] : 0 ≤ 2-α) small]
    simp only [sy,st] at ba bb ⊢
    linarith only [ba,bb,ml,ax,alt]
  have neg : sign x*(A*x+δ) ≤ 0 := by
    have e : sign x*y = -|y| := by rw [← signed y,sy]; ring
    rw [eq]
    linarith only [congrArg (fun a => C*a) e,mul_nonneg hc.le (abs_nonneg y),
      mul_nonneg hb.le (show 0 ≤ sign x*x by rw [signed]; exact abs_nonneg _)]
  have small : sign x*δ ≤ 0 := by linarith only [neg,ax]
  have p := mul_nonpos_of_nonneg_of_nonpos (by linarith only [al] : 0 ≤ 2-α) small
  rcases alternatives t x with st|st <;> simp only [sy,st] at ba bb ⊢ <;>
    linarith only [neg,p,ml,ba,bb,bpw]

#print axioms signed_bound

end Removal
end Binding
end
end GlobalEnvZ.Variation
