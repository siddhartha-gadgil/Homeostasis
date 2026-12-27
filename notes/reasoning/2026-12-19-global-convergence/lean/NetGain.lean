import NetChainNorm
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

structure Gains (k : Nine.Rates) (m : ℝ) where
  t : ℝ
  j : ℝ
  r : ℝ
  l : ℝ
  w : ℝ
  g : ℝ
  nt : 0 ≤ t
  nj : 0 ≤ j
  nr : 0 ≤ r
  nl : 0 ≤ l
  nw : 0 ≤ w
  ng : 0 ≤ g
  top : w ≤ 1
  ft : k 4 ≤ (k 4+m)*t
  fj : k 7 ≤ (k 4+m)*j
  dy : 0 < k 2+k 3+m-k 3*t
  cr : k 2 ≤ (k 2+k 3+m-k 3*t)*r
  cl : k 3*j+k 7 ≤ (k 2+k 3+m-k 3*t)*l
  ax : k 0 ≤ w*(k 0+k 1+m-k 1*r)
  ag : w*k 1*l ≤ k 0*g

theorem cancel {x a b : ℝ} (nx : 0 ≤ x) (nb : 0 ≤ b) (h : a*x^2 ≤ x*b) :
    a*x ≤ b := by
  rcases nx.eq_or_lt with h'|h'
  · simpa [← h'] using nb
  apply le_of_mul_le_mul_left _ h'
  linarith only [h]

theorem solve (hk : ∀ i, 0 < k i) (a : Gains k m) {x y u c h b : ℝ}
    (nx : 0 ≤ x) (ny : 0 ≤ y) (nc : 0 ≤ c) (nh : 0 ≤ h)
    (xrow : (k 0+k 1+m)*x^2 ≤ k 0*b+k 1*(x*y))
    (yrow : (k 2+k 3+m)*y ≤ k 2*x+k 3*u+k 7*c)
    (urow : (k 4+m)*u ≤ k 4*y+k 7*c) (bh : b ≤ x*h) :
    u ≤ a.t*(a.r*(a.w*h+a.g*c)+a.l*c)+a.j*c ∧
      x^2-a.w*b ≤ a.g*c*(a.w*h+a.g*c) := by
  have uu : u ≤ a.t*y+a.j*c := by
    have pf : 0 < k 4+m := pos_of_mul_pos_left ((hk 4).trans_le a.ft) a.nt
    apply le_of_mul_le_mul_left _ pf
    linarith only [urow,mul_le_mul_of_nonneg_right a.ft ny,mul_le_mul_of_nonneg_right a.fj nc]
  have yy : y ≤ a.r*x+a.l*c := by
    apply le_of_mul_le_mul_left _ a.dy
    linarith only [yrow,mul_le_mul_of_nonneg_left uu (hk 3).le,
      mul_le_mul_of_nonneg_right a.cr nx,mul_le_mul_of_nonneg_right a.cl nc]
  have xx : x^2 ≤ a.w*b+a.g*c*x := by
    apply le_of_mul_le_mul_left _ (hk 0)
    have yx := mul_le_mul_of_nonneg_left yy (mul_nonneg (hk 1).le nx)
    linarith only [mul_le_mul_of_nonneg_left xrow a.nw,
      mul_le_mul_of_nonneg_left yx a.nw,
      mul_le_mul_of_nonneg_right a.ax (sq_nonneg x),
      mul_le_mul_of_nonneg_right a.ag (mul_nonneg nc nx)]
  have xu : x ≤ a.w*h+a.g*c := by
    rw [← one_mul x]
    apply cancel nx (add_nonneg (mul_nonneg a.nw nh) (mul_nonneg a.ng nc))
    linarith only [xx,mul_le_mul_of_nonneg_left bh a.nw]
  exact ⟨uu.trans (add_le_add (mul_le_mul_of_nonneg_left (yy.trans (add_le_add
    (mul_le_mul_of_nonneg_left xu a.nr) le_rfl)) a.nt) le_rfl),
    by linarith only [xx,mul_le_mul_of_nonneg_left xu (mul_nonneg a.ng nc)]⟩

#print axioms solve
end
end GlobalEnvZ.Crossing.Net
