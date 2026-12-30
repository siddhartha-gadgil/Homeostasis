import NetSlowCoreShiftWindow
import NetSlowCorePoolTransfer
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



open Real
variable {X K O j : ℝ}

/-- Uniform strict remainder for the shifted entropy, in physical units. -/
theorem strict_square (py : 0 < y) (ps : 0 < s) (yb : y ≤ B) (sb : s ≤ B)
    (pl : 0 < l) (nx : -3*l ≤ X) :
    l^2/(10*B^2)*(s-y)^2 ≤ X^2/2 + l*X*(s-y)/y + 3*l^2*(s-y)^2/(y*s) := by
  have bp := py.trans_le yb
  by_cases low : s ≤ 5*y
  · apply le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg l) (by positivity : 0 < 10*y^2)
        (by gcongr : 10*y^2 ≤ 10*B^2)) (sq_nonneg (s-y)))
    field_simp
    linarith only [mul_nonneg (sq_nonneg (X*y+l*(s-y))) ps.le,
      mul_nonneg (mul_nonneg (sq_nonneg l) (sq_nonneg (s-y))) (sub_nonneg.mpr low)]
  have a : (s-y)^2 ≤ B^2 := sq_le_sq.mpr (by rw [abs_of_pos bp,abs_le]; constructor <;> linarith)
  apply le_trans (b := l^2/10)
  · field_simp
    exact a
  field_simp
  have t := mul_nonneg (mul_nonneg (sub_nonneg.mpr nx) pl.le)
    (mul_nonneg ps.le (show 0 ≤ s-4*y by linarith))
  linarith only [t,mul_nonneg (sq_nonneg (X+3*l)) (mul_pos py ps).le,
    mul_nonneg (sq_nonneg l) (sq_nonneg y),mul_nonneg (sq_nonneg l) (mul_pos py ps).le]

theorem slow_square (py : 0 < y) (ps : 0 < s) (yb : y ≤ B) (sb : s ≤ B) (nx : -3 ≤ X) :
    1/(10*B^2)*(s-y)^2 ≤ X^2/2+X*(s-y)/y+3*(s-y)^2/(y*s) := by
  simpa using strict_square py ps yb sb one_pos (by simpa using nx : -3*(1:ℝ) ≤ X)

set_option maxHeartbeats 2200000 in
theorem strict_flux (py : 0 < y) (ps : 0 < s) (yb : y ≤ B) (sb : s ≤ B)
    (pl : 0 < l) (lp : l ≤ p) (la : 3*l = a) (nx : 0 ≤ a+X)
    (hm : 0 ≤ m) (po : 0 < O) (pk : 0 < K) (pn : 0 ≤ N)
    (pd : d ≤ l^2/(10*B^2)) (eq : b*O = K*a) :
    marginal p b y s*(j-O*(s-y)-m*(s-p))-
      (s-y)/y*(j+N*(s-y)-K*a*(y-p)-K*X*(y-l)-m*(y-p)) ≤
      (marginal p b y s-(s-y)/y)*j+K*X*(s-y)+K*X^2/2-K*d*(s-y)^2 := by
  have pa : 0 < a := by linarith only [pl,la]
  have pb := nonneg_of_mul_nonneg_left ((mul_pos pk pa).le.trans eq.ge) po
  have g := mul_nonneg hm (entropy_damping py ps (pl.le.trans lp) pb)
  have e : (s-y)/y*(K*a*(y-p))-b*((s-p)/s)*(O*(s-y)) =
      -(K*(a*p*(s-y)^2/(y*s))) := by
    field_simp
    linear_combination -y*(s-p)*(s-y)*eq
  have f : (s-y)/y*(K*X*(y-l)) = K*X*(s-y)-K*(l*X*(s-y)/y) := by
    field_simp
  have r : (s-y)/y*(N*(s-y)) = N*((s-y)^2/y) := by ring
  have z : d*(s-y)^2 ≤ X^2/2+l*X*(s-y)/y+a*p*(s-y)^2/(y*s) := by
    refine le_trans (mul_le_mul_of_nonneg_right pd (sq_nonneg (s-y))) ?_
    apply le_trans (strict_square py ps yb sb pl (by linarith only [nx,la] : -3*l ≤ X))
    apply add_le_add_right; apply div_le_div_of_nonneg_right _ (mul_pos py ps).le; apply mul_le_mul_of_nonneg_right _ (sq_nonneg (s-y))
    linarith only [mul_le_mul_of_nonneg_left lp pa.le,congrArg (fun r => r*l) la]
  have zz := mul_le_mul_of_nonneg_left z pk.le
  have u := mul_le_mul_of_nonneg_left (shift_log py ps yb sb) po.le
  have v := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg (s-y)) py yb) pn
  have nn := div_nonneg (sq_nonneg (s-y)) (py.trans_le yb).le
  unfold marginal at g ⊢
  linear_combination g + e + f - r + zz + u + v + (mul_nonneg (add_pos_of_nonneg_of_pos pn po).le nn)

set_option maxHeartbeats 1500000 in
theorem strict_output (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (pl : 0 < l)
    (la : 3*l = v 0) (pd : d ≤ l^2/(10*B^2)) (py : 0 ≤ v 6) (nu : 0 ≤ u 0)
    (box : OutputRange l B v (u-v))
    (dx : HasDerivAt x (vel k m E R u v) t) (hx : x t = u-v) :
    let z := u-v
    ∃ rateValue, HasDerivAt (fun r => regularStore k l v (x r)) rateValue t ∧
      rateValue ≤ regularFeed k l v z*(k 7*z 5)+k 8*z 0*z 7+k 8*(z 0)^2/2-
        k 8*d*(z 7)^2 := by
  intro z
  let w := vel k m E R u v
  let y := v 6+l+z 6
  let s := v 6+l+Cut.total z
  have sh : s-y = z 7 := by unfold s y Cut.total; ring
  have rb : ratio k v*k 10 = k 8*v 0 := div_mul_cancel₀ _ (hk 10).ne'
  have dy : HasDerivAt (fun r => v 6+l+x r 6) (w 6) t :=
    (hasDerivAt_pi.mp dx 6).const_add _
  have ds : HasDerivAt (fun r => v 6+l+Cut.total (x r)) (w 6+w 7) t :=
    ((hasDerivAt_pi.mp dx 6).add (hasDerivAt_pi.mp dx 7)).const_add _
  have e := entropy_deriv (p := v 6+l) (b := ratio k v) dy ds
    (by rw [hx]; exact box.1.1) (by rw [hx]; exact box.2.1)
  rw [hx] at e
  refine ⟨_,e,?_⟩
  have nx : 0 ≤ v 0+z 0 := by simpa [z] using nu
  have out := strict_flux (s := s) (y := y) (j := k 7*z 5) box.1.1 box.2.1
    box.1.2 box.2.2 pl (le_add_of_nonneg_left py) la nx hm (hk 10) (hk 8) (hk 9).le pd rb
  have de : k 7*z 5+k 9*(s-y)-k 8*v 0*(y-(v 6+l))-k 8*z 0*(y-l)-m*(y-(v 6+l)) = w 6 := by
    rw [sh]
    simp [y,z,w,vel,velocity,envz_field]
    ring
  have du : k 7*z 5-k 10*(s-y)-m*(s-(v 6+l)) = w 6+w 7 := by
    rw [sh]
    simp [s,Cut.total,z,w,vel,velocity,envz_field]
    ring
  rw [de,du,sh] at out
  change marginal (v 6+l) (ratio k v) y s*(w 6+w 7)-(s-y)/y*w 6 ≤ _
  rw [sh]
  exact out

set_option maxHeartbeats 1800000 in
theorem strict_balance (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (pl : 0 < l)
    (la : 3*l = v 0) (pd : (k 9+k 10)/D/k 8 ≤ l^2/(10*B^2)) (py : 0 ≤ v 6) (nu : 0 ≤ u 0)
    (box : OutputRange l B v (u-v))
    (dx : HasDerivAt x (vel k m E R u v) t) (hx : x t = u-v) :
    let z := u-v
    ∃ d, HasDerivAt (fun r => regularBase k l v (x r)) d t ∧
      d+regularLoss k D z ≤ regularWork k l v z*(k 7*z 5) := by
  intro z
  obtain ⟨d,dd,bd⟩ := strict_output hk hm pl la pd py nu box dx hx
  refine ⟨_,((chain_deriv dx hx).div_const (weight3 k)).add (dd.div_const (k 8)),?_⟩
  have pw : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  rw [show k 8*((k 9+k 10)/D/k 8) = (k 9+k 10)/D from mul_div_cancel₀ _ (hk 8).ne'] at bd
  have q := div_le_div_of_nonneg_right bd (hk 8).le
  have e : k 8*z 0*z 7/k 8 = z 0*z 7 := by have := hk 8; field_simp
  have f : k 8*(z 0)^2/2/k 8 = (z 0)^2/2 := by have := hk 8; field_simp
  have g : weight3 k*z 0*z 7/weight3 k = z 0*z 7 := by field_simp
  have n := div_nonneg (mul_nonneg hm (chain_nn hk z)) pw.le
  unfold regularLoss regularWork
  unfold weight3 at g n ⊢
  dsimp only [z] at e f g n ⊢
  linear_combination q + 2*n - g + e + f


#print axioms slow_square
#print axioms strict_balance
end
end GlobalEnvZ.Crossing.Net.SlowCore
