import VariationSlowSign
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
namespace Removal

set_option maxHeartbeats 600000 in
theorem blend_bound {x y z w t δ A B C D F J b a c L m : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (hf : 0 < F)
    (hj : 0 < J) (hm : 0 < m) (bp : 0 < b) (ap : 0 < a) (cp : 0 ≤ c) (al : a+c ≤ 1)
    (pos : 0 < L) (sy : 2 * |y| ≤ L) (sx : 2 * |x| ≤ L)
    (bound : (1-(a+c))*C < D+F+m) (margin : J*c < A+m)
    (sum : y+z+w+t = -(a+c)*x) (eq : δ = -(A+B)*x+C*y) (dep : a*δ = b*w) :
    (2-(a+c))*sign x*δ + (sign t-sign y)*(A*x+δ) - b*|w| -
      c*sign t*δ + J*c*(sign w-sign t)*x +
      D*((sign z-sign y)*y) + F*((sign y-sign z)*z) < m*L := by
  have wc : b*|w| = a*(sign w*δ) := by
    rw [← signed w,mul_left_comm,← dep,mul_left_comm]
  have sp := add_pos_of_pos_of_nonneg ap cp
  rcases alternatives w t with same|opp
  · have bb := mul_pos (div_pos sp ap) bp
    have ed : (a+c)*δ = (a+c)/a*b*w := by
      rw [mul_assoc,← dep,← mul_assoc,div_mul_cancel₀ _ ap.ne']
    have sq := signed_bound ha hb hc hd hf hm bb sp al pos sy bound sum eq ed
    rw [← signed w,mul_left_comm _ (sign w),← ed] at sq
    rw [wc,same,sub_self,mul_zero,zero_mul,add_zero]
    rw [same] at sq
    linarith only [sq]
  have fr := flux hd.le y z
  have rf := flux hf.le z y
  have ww : 0 ≤ sign w*δ := nonneg_of_mul_nonneg_right
    (wc ▸ mul_nonneg bp.le (abs_nonneg w)) ap
  suffices (2-(a+c))*sign x*δ + (sign t-sign y)*(A*x+δ) - b*|w| -
      c*sign t*δ + J*c*(sign w-sign t)*x < m*L by linarith only [this,fr,rf]
  have neg (e : sign y = -sign x) : sign x*(A*x+δ) ≤ 0 := by
    have v := signed y
    rw [e] at v
    rw [eq]
    linarith only [congrArg (fun a => C*a) v,mul_nonneg hc.le (abs_nonneg y),
      mul_nonneg hb.le (show 0 ≤ sign x*x by rw [signed]; exact abs_nonneg _)]
  rw [wc,opp]
  rw [opp] at ww
  rcases alternatives t x with st|st
  · rw [st] at ww ⊢
    have h1 : 0 ≤ -(sign x*δ) := by linarith only [ww]
    have h2 := mul_nonneg (by linarith only [ap,al] : 0 ≤ 1-c) h1
    have h3 := mul_nonneg (mul_nonneg hj.le cp) (show 0 ≤ sign x*x by rw [signed]; exact abs_nonneg _)
    have h4 : (sign x-sign y)*(A*x+δ) ≤ 0 := by
      rcases alternatives y x with e|e
      · simp [e]
      rw [e]
      linarith only [neg e]
    linarith only [h2,h3,h4,mul_pos hm pos]
  rw [st,neg_neg] at ww ⊢
  have xy : (sign x-sign y)*(A*x+δ) ≤ 0 := by
    rcases alternatives y x with e|e
    · simp [e]
    rw [e]
    linarith only [neg e]
  have gap := head_bound (a := A) hm margin (x := x) (s := t) pos sx
  rw [st] at gap
  linarith only [gap,xy,mul_nonneg ap.le ww]

#print axioms blend_bound

end Removal
end Binding
end
end GlobalEnvZ.Variation
