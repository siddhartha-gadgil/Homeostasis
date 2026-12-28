import NetSlowCoreAxisCore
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


def axisCeiling (P : ℝ) := P+4*P^2
def axisATP (P : ℝ) := P*(P+axisCeiling P)
def axisMass (P : ℝ) := 1+axisATP P+(1+P)*(P+axisATP P)*axisATP P
def axisRatio (P : ℝ) := axisMass P*(1+16*axisCost P)

theorem axis_ceiling (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (w : ExchangeWindow k P) (o : k 10 ≤ P) :
    k 10+(k 4+k 10)*exchangeGain k m ≤ axisCeiling P := by
  have p := zero_lt_one.trans_le w.unit
  have a : exchangeGain k m ≤ 2*P := by
    apply (div_le_iff₀ (add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm)).mpr
    linarith only [w.cd,mul_pos p (hk 4),mul_nonneg p.le hm]
  have r : k 4+k 10 ≤ 2*P := by linarith only [w.f,o]
  unfold axisCeiling
  linarith only [o,mul_le_mul_of_nonneg_left a (add_pos (hk 4) (hk 10)).le,
    mul_le_mul_of_nonneg_right r p.le]

set_option maxHeartbeats 2000000 in
theorem axis_dosage (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (w : ExchangeWindow k P) (o : k 10 ≤ P) (sm : m ≤ axisCeiling P)
    (dosage : axisRatio P*R ≤ E) : 16*axisCost P*R ≤ v 3 := by
  have p := zero_lt_one.trans_le w.unit
  have pc : 0 < axisCeiling P := by unfold axisCeiling; positivity
  have pt : 0 < axisATP P := by unfold axisATP; positivity
  have pa : 0 < axisMass P := by unfold axisMass; positivity
  have a := hp.2 0
  have t := hp.2 2
  have h := hp.2 7
  have i := hp.2 3
  have j := hp.2 5
  have y := hp.2 6
  simp [envz_field] at a t h i j y
  have n := hp.1
  have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have r : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have rv : 0 < R+v 3 := by linarith only [r,n 3,n 4,n 5,n 6,n 7]
  have s : k 4*v 2 ≤ (P+axisCeiling P)*(R+v 3) := by
    have eq : k 4*v 2 = k 10*v 7+m*(v 3+v 5+v 6+v 7) := by linarith only [h,i,j,y]
    have l : v 3+v 5+v 6+v 7 ≤ R+v 3 := by linarith only [r,n 4]
    have u : v 7 ≤ R+v 3 := by linarith only [r,n 3,n 4,n 5,n 6]
    linarith only [eq,mul_le_mul o u (n 7).le p.le,
      mul_le_mul sm l (by have := n 3; have := n 5; have := n 6; have := n 7; positivity) pc.le]
  have bt : v 2 ≤ axisATP P*(R+v 3) := by
    unfold axisATP
    linarith only [mul_le_mul_of_nonneg_right w.fi (n 2).le,mul_le_mul_of_nonneg_left s p.le]
  have bz : v 1 ≤ (P+axisATP P)*v 2 := by
    apply le_of_mul_le_mul_left _ (hk 2)
    have c : k 3+k 4+m ≤ (P+axisATP P)*k 2 := by
      unfold axisATP
      linarith only [w.dc,w.f,sm,mul_le_mul_of_nonneg_left w.c (add_pos p pc).le]
    linarith only [t,mul_le_mul_of_nonneg_right c (n 2).le]
  have ba : v 0 ≤ P*v 1 := by
    apply le_of_mul_le_mul_left _ (hk 0)
    linarith only [a,h,mul_le_mul_of_nonneg_right w.ba (n 1).le,
      mul_nonneg hm (n 0).le,mul_nonneg hm (n 7).le]
  have b : E ≤ axisMass P*(R+v 3) := by
    unfold axisMass
    linarith only [e,r,n 4,n 6,ba,bt,mul_le_mul_of_nonneg_left
      (bz.trans (mul_le_mul_of_nonneg_left bt (add_pos p pt).le)) (add_pos zero_lt_one p).le]
  apply le_of_mul_le_mul_left _ pa
  unfold axisRatio at dosage
  linarith only [dosage,b]

#print axioms axis_ceiling
#print axioms axis_dosage
end
end GlobalEnvZ.Crossing.Net.SlowCore
