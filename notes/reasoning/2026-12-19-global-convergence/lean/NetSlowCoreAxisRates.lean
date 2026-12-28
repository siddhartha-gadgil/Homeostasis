import NetSlowCoreAxisOutput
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


def release (k : Nine.Rates) (m : ℝ) (v : Species) := k 6+k 7+m+k 5*v 3
def clearance (k : Nine.Rates) (m : ℝ) (v : Species) := k 9+k 10+m+k 8*v 0

theorem axis_gains (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hp : Growth.PositiveSteady k m E R v) :
    ∃ l b g f : ℝ, l = release k m v ∧ b = clearance k m v ∧
      0 < l ∧ 0 < b ∧ 0 < g ∧ 0 < f ∧ 4*g ≤ l ∧ 4*f ≤ b ∧
      l*g = k 7*(k 5*v 3) ∧ b*f = k 10*(k 8*v 0) := by
  have aux (a x y : ℝ) (pa : 0 < a) (px : 0 < x) (py : 0 < y) :
      0 < a+x+m+y ∧ 0 < x*y/(a+x+m+y) ∧
      4*(x*y/(a+x+m+y)) ≤ a+x+m+y ∧ (a+x+m+y)*(x*y/(a+x+m+y)) = x*y := by
    have p : 0 < a+x+m+y := by positivity
    refine ⟨p,by positivity,?_,mul_div_cancel₀ _ p.ne'⟩
    rw [← mul_div_assoc,div_le_iff₀ p]
    have e : x+y ≤ a+x+m+y := by linarith only [pa,hm]
    linarith only [sq_nonneg (x-y),mul_self_le_mul_self (by positivity) e]
  obtain ⟨l,g,r,e⟩ := aux _ _ _ (hk 6) (hk 7) (mul_pos (hk 5) (hp.1 3))
  obtain ⟨b,f,t,h⟩ := aux _ _ _ (hk 9) (hk 10) (mul_pos (hk 8) (hp.1 0))
  exact ⟨_,_,_,_,rfl,rfl,l,b,g,f,r,t,e,h⟩

theorem axis_transfer (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M) (bh : ∀ z ∈ S, |(z-v) 7| ≤ M)
    (pr : 16*axisCost P*R ≤ v 3)
    (el : l = release k m v) (ge : l*g = k 7*(k 5*v 3)) :
    Tracks k m E R S v 5 (-k 7) g l (g*M/8) := by
  intro z hz
  have mn := (abs_nonneg _).trans (bu z hz)
  have bx (i) (hi : i ∈ S) := (axis_scale hk hm hs hp hi w o bu bh).2.1
  have bc := (pool_transfer hk hm hs hp tp bx
    (fun i hi => (bu i hi).trans (show M ≤ axisCost P*M by
      linarith only [mn,mul_le_mul_of_nonneg_right (axis_cost w.unit) mn])) hz).1
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have r : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have dp : |(z-v) 3| ≤ 2*axisCost P*M := by
    have h := abs_le.mp (bx z hz)
    have j := abs_le.mp bc
    simp only [mobile,Pi.sub_apply] at h j ⊢
    apply abs_le.mpr
    constructor <;> linarith only [h,j,a,b]
  have eq : vel k m E R z v 5+l*(z-v) 5 =
      -k 5*v 3*Cut.total (z-v)+k 5*z 4*(z-v) 3 := by
    rw [el]
    simp [release,vel,velocity,envz_field,Cut.total]
    linear_combination k 5*v 3*(r-s)
  have e : (-k 7)*vel k m E R z v 5+l*axisSignal 5 (-k 7) g (z-v) =
      -(k 7*k 5*z 4*(z-v) 3) := by
    unfold axisSignal
    linear_combination -k 7*eq - Cut.total (z-v)*ge
  rw [e,abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (mul_pos (hk 7) (hk 5)).le (hs.nonneg z hz 4))]
  have c := mul_le_mul_of_nonneg_left (regulator_cap hs hz).1 (mul_pos (hk 7) (hk 5)).le
  linarith only [mul_le_mul_of_nonneg_right c (abs_nonneg ((z-v) 3)),
    mul_le_mul_of_nonneg_left dp ((mul_nonneg (mul_pos (hk 7) (hk 5)).le
      (hs.nonneg z hz 4)).trans c),
    mul_le_mul_of_nonneg_right pr (mul_nonneg (mul_pos (hk 7) (hk 5)).le mn),
    congrArg (fun h => h*M) ge]

#print axioms axis_gains
#print axioms axis_transfer
end
end GlobalEnvZ.Crossing.Net.SlowCore
