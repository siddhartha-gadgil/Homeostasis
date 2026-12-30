import PaperSquare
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

def entropyGap (s y : ℝ) := s*(log s-log y)+y-s

theorem gap_bounds (pa : 0 < a) (pt : 0 < T)
    (ly : a ≤ 6*y) (ls : a ≤ 6*s) (uy : y ≤ T*a) (us : s ≤ T*a) :
    1/(4*T)*(s-y)^2 ≤ a*entropyGap s y ∧ a*entropyGap s y ≤ 6*(s-y)^2 := by
  have py : 0 < y := by linarith
  have ps : 0 < s := by linarith
  let w := (s+y)/2
  have pw : 0 < w := by unfold w; positivity
  have h := shift_log (B := T*a) py pw uy (by unfold w; linarith)
  rw [div_le_iff₀ (mul_pos pt pa)] at h
  have h' : (w-y)^2 ≤ T*a*entropyGap s y := by
    have e : (w-y)*(log w-log y) ≤ entropyGap s y := by
      have z : w-y = s-w := by unfold w; ring
      rw [z]
      unfold entropyGap
      linarith only [log_gap pw ps,log_gap py pw]
    linarith only [h,mul_le_mul_of_nonneg_left e (mul_pos pt pa).le]
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 4*T)]
    unfold w at h'
    linarith only [h']
  have z : entropyGap s y ≤ |s-y| * |log s-log y| := by
    rw [← abs_mul]
    unfold entropyGap
    linarith only [log_gap ps py,le_abs_self ((s-y)*(log s-log y))]
  have l := mul_le_mul_of_nonneg_left (shifted_log_bound pa ly ls) (abs_nonneg (s-y))
  have e := sq_abs (s-y)
  linarith only [l,e,mul_le_mul_of_nonneg_left z pa.le]

theorem gap_pair {V W H U : ℝ} (t1 : 1 ≤ T) (pe : 0 < e)
    (ev : e*T ≤ 1/(8*T^2)) (pv : 0 ≤ V) (vt : V ≤ T)
    (wl : 1/T ≤ W) (wt : W ≤ T)
    (hh : 1/(4*T)*h^2 ≤ H ∧ H ≤ 6*h^2)
    (uu : 1/(4*T)*s^2 ≤ U ∧ U ≤ 6*s^2) :
    e*s^2 ≤ V*H+W*U-e*V*s*h ∧ V*H+W*U-e*V*s*h ≤ 7*T*(s^2+h^2) := by
  have pt := zero_lt_one.trans_le t1
  have et := (le_mul_of_one_le_right pe.le t1).trans ev
  have ve := (mul_le_mul_of_nonneg_left vt pe.le).trans ev
  have small : 1/(8*T^2) ≤ 1/(4*T) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have a : e*V*h^2 ≤ V*H := by
    linarith only [mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (et.trans small) (sq_nonneg h)).trans hh.1) pv]
  have b : 1/(4*T^2)*s^2 ≤ W*U := by
    rw [show 1/(4*T^2) = 1/T*(1/(4*T)) by field_simp,mul_assoc]
    exact mul_le_mul wl uu.1 (by positivity) ((by positivity : 0 ≤ 1/T).trans wl)
  have w := lt_of_lt_of_le (by positivity : 0 < 1/T) wl
  have el : e*V ≤ T := by
    apply ve.trans
    rw [div_le_iff₀ (by positivity : 0 < 8*T^2)]
    linarith only [one_le_pow₀ t1 (n:=3)]
  constructor
  · have eq : 1/(4*T^2) = 2*(1/(8*T^2)) := by field_simp; norm_num
    rw [eq] at b
    linarith only [a,b,mul_le_mul_of_nonneg_right et (sq_nonneg s),
      mul_le_mul_of_nonneg_right ve (sq_nonneg s),mul_nonneg (mul_nonneg pe.le pv) (sq_nonneg s),mul_nonneg (mul_nonneg pe.le pv) (sq_nonneg (s-2*h))]
  linarith only [mul_le_mul_of_nonneg_left hh.2 pv,mul_le_mul_of_nonneg_left uu.2 w.le,
    mul_le_mul_of_nonneg_right vt (sq_nonneg h),mul_le_mul_of_nonneg_right wt (sq_nonneg s),
    mul_nonneg (mul_nonneg pe.le pv) (sq_nonneg (s+h)),
    mul_le_mul_of_nonneg_right el (add_nonneg (sq_nonneg h) (sq_nonneg s)),
    mul_nonneg pt.le (add_nonneg (sq_nonneg h) (sq_nonneg s))]

def directEnergy (k : Nine.Rates) (e : ℝ) (v z : Species) :=
  regularBase k (v 0/3) v z-e/(k 8*v 0)*(Cut.total z*z 7)

structure ScaleBounds (k : Nine.Rates) (m T : ℝ) (v : Species) : Prop where
  inv : 1 ≤ T*(k 8*v 0)
  oi : 1 ≤ T*k 10
  c1 : k 1/k 0/k 2 ≤ T
  c2 : k 1/k 0*(k 3/k 2)/k 4 ≤ T
  a : k 8*v 0+k 9+k 10+2*m ≤ T*(k 8*v 0)
  b1 : 1/T ≤ k 1/k 0
  b2 : 1/T ≤ k 1/k 0*(k 3/k 2)
  c0 : 1/k 0 ≤ T
  b3 : 1/T ≤ k 1/k 0*(k 3/k 2)/k 4
  o : k 10 ≤ T

theorem chain_compare (hk : ∀ i, 0 < k i) (pt : 0 < T)
    (h : ScaleBounds k m T v) (small : e ≤ 1/T/2) (z : Species) :
    e*(mobile z)^2 ≤ chain k z/weight3 k ∧ chain k z/weight3 k ≤ 7*T*deviation z := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  let x := z 0+z 7
  let y := z 0+z 7+z 1
  have eq : chain k z/weight3 k =
      (1/k 0*x^2 + k 1/k 0/k 2*y^2 + k 1/k 0*(k 3/k 2)/k 4*(mobile z)^2)/2 := by
    unfold x y chain weight3
    field_simp
  rw [eq]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (show 2*e ≤ k 1/k 0*(k 3/k 2)/k 4 by
      linarith [h.b3]) (sq_nonneg (mobile z)),show 0 ≤ 1/k 0*x^2 by positivity,
      show 0 ≤ k 1/k 0/k 2*y^2 by positivity]
  have cmp : x^2+y^2+(mobile z)^2 ≤ 14*deviation z := by
    unfold x y mobile deviation
    linarith only [sq_nonneg (z 0-z 7),sq_nonneg (z 0+z 7-z 1),
      sq_nonneg (z 0+z 7+z 1-z 2),sq_nonneg (z 2),sq_nonneg (z 1),sq_nonneg (Cut.total z)]
  linarith only [mul_le_mul_of_nonneg_right h.c0 (sq_nonneg x),
    mul_le_mul_of_nonneg_right h.c1 (sq_nonneg y),mul_le_mul_of_nonneg_right h.c2 (sq_nonneg (mobile z)),
    mul_le_mul_of_nonneg_left cmp pt.le]

set_option maxHeartbeats 2000000 in
theorem direct_compare (hk : ∀ i, 0 < k i) (pa : 0 < v 0)
    (t1 : 1 ≤ T) (pe : 0 < e) (ev : e*T ≤ 1/(8*T^2))
    (sc : ScaleBounds k m T v) (bt : B ≤ T)
    (ref : SafeRange v v B) (box : SafeRange v u B) :
    let z := u-v
    e*((mobile z)^2+(Cut.total z)^2) ≤ directEnergy k e v z ∧
      directEnergy k e v z ≤ 14*T*deviation z := by
  intro z
  have pt := zero_lt_one.trans_le t1
  have h8 := hk 8
  have h10 := hk 10
  let p := v 6+v 0/3
  let s := p+Cut.total z
  let y := p+z 6
  have f := mul_le_mul_of_nonneg_right bt pa.le
  have a := gap_bounds pa pt box.1 box.2.1 (box.2.2.1.2.trans f) (box.2.2.2.2.trans f)
  change 1/(4*T)*(s-y)^2 ≤ v 0*entropyGap s y ∧ v 0*entropyGap s y ≤ 6*(s-y)^2 at a
  rw [show s-y = z 7 by unfold s y Cut.total; ring] at a
  have b := gap_bounds pa pt box.2.1 ref.1 (box.2.2.2.2.trans f) (ref.2.2.1.2.trans f)
  simp only [sub_self,Pi.zero_apply,add_zero] at b
  change 1/(4*T)*(p-s)^2 ≤ v 0*entropyGap p s ∧ v 0*entropyGap p s ≤ 6*(p-s)^2 at b
  rw [show (p-s)^2 = (Cut.total z)^2 by unfold s; ring] at b
  have l := gap_pair t1 pe ev (by positivity : 0 ≤ 1/(k 8*v 0))
    ((div_le_iff₀ (by positivity)).mpr sc.inv) (one_div_le_one_div_of_le h10 sc.o)
    ((div_le_iff₀ h10).mpr sc.oi) a b
  have eq : directEnergy k e v z = chain k z/weight3 k +
      (1/(k 8*v 0)*(v 0*entropyGap s y)+1/k 10*(v 0*entropyGap p s)-
      e*(1/(k 8*v 0))*Cut.total z*z 7) := by
    unfold directEnergy regularBase regularStore entropy entropyGap ratio s y p
    field_simp
    ring
  have small : e ≤ 1/T/2 := by
    apply le_trans ((le_mul_of_one_le_right pe.le t1).trans ev)
    field_simp
    linarith
  have c := chain_compare hk pt sc small z
  rw [eq]
  have h : (Cut.total z)^2+(z 7)^2 ≤ deviation z := by
    unfold deviation
    linarith only [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]
  constructor
  · linarith only [c.1,l.1]
  linarith only [c.2,l.2,mul_le_mul_of_nonneg_left h pt.le]

#print axioms direct_compare
end
end GlobalEnvZ.Crossing.Net.SlowCore
