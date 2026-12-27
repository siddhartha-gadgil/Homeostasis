import NetAllCaptureColumns
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

theorem strict {a y r u q : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9) (hl : l=b+g+(b+g+d+f+1)+1)
    (pr : 0 ≤ r) (pu : 0 ≤ u) (small : k 8*y*(2*f+1) ≤ 1)
    (gap : l*k 5*(r+u) < q) (one : q ≤ 1) (tr : q ≤ k 7) (rem : q ≤ k 8*a+m)
    (v : Species) (hn : ∀ i, 0 ≤ v i) (h3 : v 3 ≤ total v) (h4 : v 4 ≤ total v)
    (hv : 0 ≤ sum b g d f l (major k m a y r u v)) : v = 0 := by
  rw [columns v hd hg hb hf hl] at hv
  apply vanish hn h3 h4
  by_contra! ht
  have lt : l*k 5*(r*v 3+u*v 4) < q*total v := by
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right gap ht)
    rw [mul_assoc (l*k 5),add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left h3 pr) (mul_le_mul_of_nonneg_left h4 pu))
      (mul_pos pl (hk 5)).le
  have pos : 0 ≤ sum b g d f l v-v 6 := by
    unfold sum
    linarith only [mul_nonneg (add_pos (add_pos pb pg) pd).le (hn 0),
      mul_nonneg (add_pos pb pg).le (hn 1),mul_nonneg pb.le (hn 2),mul_nonneg pl.le (hn 5),
      mul_nonneg (add_pos (add_pos (add_pos pb pg) pd) pf).le (hn 6),mul_nonneg pf.le (hn 7)]
  unfold total at lt
  linarith only [lt,hv,mul_nonneg hm pos,mul_nonneg (sub_nonneg.mpr small) (hn 0),
    mul_nonneg (mul_pos pl (hk 6)).le (hn 5),mul_le_mul_of_nonneg_right one (hn 0),
    mul_le_mul_of_nonneg_right one (hn 1),mul_le_mul_of_nonneg_right one (hn 2),
    mul_le_mul_of_nonneg_right tr (hn 5),mul_le_mul_of_nonneg_right rem (hn 6),
    mul_le_mul_of_nonneg_right one (hn 7)]

theorem zero (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (tx : envzCons x = ![E,R]) (tp : envzCons p = ![E,R])
    (h : normW b g d f l (x-p) ≤ 0) : x = p := by
  let v : Species := fun i => |(x-p) i|
  have hn (i) : 0 ≤ v i := abs_nonneg _
  obtain ⟨u,w⟩ := pools tx tp
  have e : v = 0 := by
    apply vanish hn u w
    change sum b g d f l v ≤ 0 at h
    unfold sum at h
    have z (a : ℝ) (ha : 0 < a) (i : Fin 8) (le : a*v i ≤ 0) : v i ≤ 0 :=
      nonpos_of_mul_nonpos_right le ha
    have h0 := mul_nonneg (add_pos (add_pos pb pg) pd).le (hn 0)
    have h1 := mul_nonneg (add_pos pb pg).le (hn 1)
    have h2 := mul_nonneg pb.le (hn 2)
    have h5 := mul_nonneg pl.le (hn 5)
    have h6 := mul_nonneg (by positivity : 0 ≤ b+g+d+f+1) (hn 6)
    have h7 := mul_nonneg pf.le (hn 7)
    unfold total
    linarith [z (b+g+d) (by positivity) 0 (by linarith),z (b+g) (by positivity) 1 (by linarith),
      z b pb 2 (by linarith),z l pl 5 (by linarith),z (b+g+d+f+1) (by positivity) 6 (by linarith),
      z f pf 7 (by linarith)]
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun e i))

#print axioms strict
#print axioms zero
end AllCapture
end
end GlobalEnvZ.Crossing.Net
