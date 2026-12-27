import AreaPeak
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

def det (d : ℝ) := (2+d)^2*(1+d)-(1+d)-(2+d)
def factor (d : ℝ) := 2/3-5*d/9
def discount (Y m : ℝ) := min (Y/25-1/50) (3/10) + 2*m

def margin (Y m d : ℝ) :=
  Y^2*(2+d)^2*(1+50*m) +
    det d * (((1+50*m)*Y+1)*factor d - (Y^2+4*Y+2+d*(Y+1)))

set_option maxHeartbeats 1500000
private theorem test2 {x m : ℝ} (hx : 0 ≤ x) (hu : x ≤ 6) (hm : 0 ≤ m) (hs : m ≤ 1/50) :
    0 < margin (2+x) m (3/50+x/25+2*m) := by
  have a := sub_nonneg.mpr hs
  have b := sub_nonneg.mpr hu
  suffices 0 <
      2/28125*x^4*m*(6-x) +
      16/1125*x^4*m*(1/50-m) +
      16/15*x^3*m^2*(1/50-m) +
      320/9*x^2*m^3*(1/50-m) +
      4000/9*x*m^4*(1/50-m) +
      239/3515625*x^4*(6-x) +
      3008/3*x*m^3*(1/50-m) +
      8000/9*m^4*(1/50-m) +
      11389/1406250*x^3*(6-x) +
      1888*m^3*(1/50-m) +
      347131/1562500*x^2*(6-x) +
      77071/28125000*x*(6-x) +
      155961/3125000 +
      49608901/62500*m +
      11083442/5625*m^2 +
      23536/75*m^3 +
      36347957/9375000*x +
      320630339/375000*x*m +
      2046749/1125*x*m^2 +
      104392/225*x*m^3 +
      67428979/281250*x^2*m +
      258986/625*x^2*m^2 +
      29992/225*x^2*m^3 +
      216406/28125*x^3*m +
      35624/5625*x^3*m^2 +
      962/15625*x^4*m by
    unfold margin det factor
    convert this using 1
    ring
  positivity

private theorem test8 {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hs : m ≤ 1/50) :
    0 < margin (8+x) m (3/10+2*m) := by
  have a := sub_nonneg.mpr hs
  suffices 0 <
      4000/9*x*m^4*(1/50-m) +
      10304/9*x*m^3*(1/50-m) +
      32000/9*m^4*(1/50-m) +
      9184*m^3*(1/50-m) +
      116563/5000 +
      2037112/125*m +
      6560576/225*m^2 +
      191648/25*m^3 +
      98777/5000*x +
      36754541/9000*x*m +
      1615609/225*x*m^2 +
      62632/25*x*m^3 +
      2013/1000*x^2 +
      6379/25*x^2*m +
      2202/5*x^2*m^2 +
      192*x^2*m^3 by
    unfold margin det factor
    convert this using 1
    ring
  positivity


theorem margin_pos {Y m : ℝ} (hy : 2 ≤ Y) (hm : 0 ≤ m) (hs : m ≤ 1/50) :
    0 < margin Y m (discount Y m) := by
  unfold discount
  rcases le_total Y 8 with h|h
  · rw [min_eq_left (by linarith : Y/25-1/50 ≤ 3/10)]
    convert test2 (x := Y-2) (by linarith) (by linarith) hm hs using 2 <;> ring
  · rw [min_eq_right (by linarith : 3/10 ≤ Y/25-1/50)]
    convert test8 (x := Y-8) (by linarith) hm hs using 2
    ring

#print axioms margin_pos
/-- Six minima on the complete set suffice to rule out a peak.
X, Z and T are the minima of the three cumulative sensor amounts, z and t
the free and ATP-bound amounts, and D the minimum of Y a - h.
Each concentration here is divided by instantaneous supply. -/
theorem no_peak {Y m d X Z T z t D : ℝ} (hy : 2 ≤ Y) (hm : 0 ≤ m) (hs : m ≤ 1/50)
    (hd : d = discount Y m)
    (hX : Z ≤ (2+d)*X) (hZ : X+T+1 ≤ (2+d)*Z) (hT : Z+1 ≤ (1+d)*T)
    (hz : D+Y*t+Y ≤ (2+d)*Y*z) (ht : z ≤ (2+d)*t)
    (low : 0 ≤ D) (hD : Y^2*Z+Y*z ≤ (Y^2+4*Y+2+d*(Y+1))*D)
    (hi : (1+50*m)*D ≤ 1) : False := by
  have dp : 0 ≤ d := by rw [hd,discount]; exact add_nonneg (le_min (by linarith) (by norm_num)) (by positivity)
  have du : d ≤ 34/100 := by rw [hd,discount]; linarith [min_le_right (Y/25-1/50) (3/10)]
  have yp : 0 < Y := by linarith
  have detp : 0 < det d := by
    rw [show det d = 1+6*d+5*d^2+d^3 by unfold det; ring]
    positivity
  have stock : (2+d)^2 ≤ det d * Z := by
    unfold det
    linear_combination (1+d)*hX + ((2+d)*(1+d))*hZ + (2+d)*hT
  have free : factor d * (D+Y) ≤ Y*z := by
    have a : ((2+d)^2-1)*factor d ≤ 2+d := by
      unfold factor
      linarith only [sq_nonneg d,show 0 ≤ d^3 by positivity]
    apply le_of_mul_le_mul_left _ (show 0 < (2+d)^2-1 by nlinarith)
    linear_combination (D+Y)*a + (2+d)*hz + Y*ht
  have c : 0 ≤ Y^2+4*Y+2+d*(Y+1)-factor d := by
    unfold factor
    nlinarith
  have stop : margin Y m d ≤ 0 := by
    unfold margin
    linear_combination (Y^2*(1+50*m))*stock + (det d*(1+50*m))*free +
      (det d*(1+50*m))*hD + (det d*(Y^2+4*Y+2+d*(Y+1)-factor d))*hi
  exact (margin_pos hy hm hs).not_ge (hd ▸ stop)

#print axioms no_peak

end
end GlobalEnvZ.Area
