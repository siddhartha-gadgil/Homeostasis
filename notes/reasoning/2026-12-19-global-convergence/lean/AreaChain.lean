import AreaMargin
namespace GlobalEnvZ.Area
noncomputable section

variable {ι : Type} {Y m : ℝ}

/-- Sensor concentrations and shifted output divided by the instantaneous
supply. L is the actual scaled output, s the effective dilution. -/
structure Chain (ι : Type) (Y : ℝ) where
  a : ι → ℝ
  z : ι → ℝ
  t : ι → ℝ
  h : ι → ℝ
  y : ι → ℝ
  L : ι → ℝ
  s : ι → ℝ
  w : ι → ℝ
  nn : ∀ i, 0 ≤ a i ∧ 0 ≤ z i ∧ 0 ≤ t i ∧ 0 ≤ h i
  output : ∀ i, 0 ≤ L i ∧ L i ≤ Y
  source : ∀ i, w i ≤ 1
  lower : ∀ i, -(1/50) ≤ s i
  shifted : ∀ i, y i ≤ 3*a i/2 + z i + t i/2 + h i
  sign : ∀ i, L i < 1 → y i ≤ 0
  maximum : ∀ A Z T H B : ℝ, ∃ i,
    (∀ j, A*a j + Z*z j + T*t j + H*h j + B*y j ≤
      A*a i + Z*z i + T*t i + H*h i + B*y i) ∧
    s i * (A*a i + Z*z i + T*t i + H*h i + B*y i) =
      A*(z i - a i + 2*h i - L i*a i) + Z*(a i+t i-2*z i+1) +
      T*(z i-2*t i) + H*(L i*a i-2*h i) + B*(w i-L i*a i+h i)

namespace Chain
variable (c : Chain ι Y)

theorem minimum (A Z T H : ℝ) : ∃ i,
    (∀ j, A*c.a i + Z*c.z i + T*c.t i + H*c.h i ≤
      A*c.a j + Z*c.z j + T*c.t j + H*c.h j) ∧
    c.s i * (A*c.a i + Z*c.z i + T*c.t i + H*c.h i) =
      A*(c.z i-c.a i+2*c.h i-c.L i*c.a i) + Z*(c.a i+c.t i-2*c.z i+1) +
      T*(c.z i-2*c.t i) + H*(c.L i*c.a i-2*c.h i) := by
  obtain ⟨i,h,e⟩ := c.maximum (-A) (-Z) (-T) (-H) 0
  exact ⟨i,fun j => by linarith only [h j],by linarith only [e]⟩

theorem exclude (hy : 2 ≤ Y) (hm : 0 ≤ m) (hs : m ≤ 1/50)
    (upper : ∀ i, c.s i ≤ discount Y m)
    (peak : ∃ i, (1+50*m)*(Y*c.a i-c.h i) ≤ 1) : False := by
  obtain ⟨i,mi,di⟩ := c.minimum 1 0 0 1
  obtain ⟨j,mj,dj⟩ := c.minimum 1 1 0 1
  obtain ⟨k,mk,dk⟩ := c.minimum 1 1 1 1
  obtain ⟨u,mu,du⟩ := c.minimum 0 1 0 0
  obtain ⟨v,mv,dv⟩ := c.minimum 0 0 1 0
  obtain ⟨r,mr,dr⟩ := c.minimum Y 0 0 (-1)
  simp only [zero_mul,one_mul,neg_one_mul,zero_add,add_zero,← sub_eq_add_neg] at *
  have yp : 0 < Y := by linarith
  let D := Y*c.a r-c.h r
  have eq : Y*(c.z r + c.h r) ≤ (Y+2+c.s r)*D := by
    unfold D
    linarith only [dr,mul_nonneg (add_pos yp one_pos).le
      (mul_nonneg (sub_nonneg.mpr (c.output r).2) (c.nn r).1)]
  have low : 0 ≤ D := nonneg_of_mul_nonneg_right
    ((mul_nonneg yp.le (add_nonneg (c.nn r).2.1 (c.nn r).2.2.2)).trans eq)
    (by linarith [c.lower r])
  obtain ⟨p,hp⟩ := peak
  apply no_peak (X := c.a i+c.h i) (Z := c.a j+c.z j+c.h j)
    (T := c.a k+c.z k+c.t k+c.h k) (z := c.z u) (t := c.t v) hy hm hs rfl
    _ _ _ _ _ low
  · unfold D
    have e := mul_le_mul_of_nonneg_left eq (by linarith : 0 ≤ Y+1)
    unfold D at e
    linarith only [e,mul_le_mul_of_nonneg_left (mj r) (sq_nonneg Y),
      mul_le_mul_of_nonneg_left (mu r) yp.le,
      mul_le_mul_of_nonneg_right (upper r) (mul_nonneg (by linarith : 0 ≤ Y+1) low)]
  · exact (mul_le_mul_of_nonneg_left (mr p) (by positivity)).trans hp
  · linarith only [di,mj i,(c.nn i).2.2.2,mul_le_mul_of_nonneg_right (upper i)
      (add_nonneg (c.nn i).1 (c.nn i).2.2.2)]
  · obtain ⟨a,z,_,h⟩ := c.nn j
    linarith only [dj,mi j,mk j,mul_le_mul_of_nonneg_right (upper j)
      (add_nonneg (add_nonneg a z) h)]
  · obtain ⟨a,z,t,h⟩ := c.nn k
    linarith only [dk,mj k,mul_le_mul_of_nonneg_right (upper k)
      (add_nonneg (add_nonneg (add_nonneg a z) t) h)]
  · unfold D
    have ez : c.a u+c.t u+1 ≤ (2+discount Y m)*c.z u := by
      linarith only [du,mul_le_mul_of_nonneg_right (upper u) (c.nn u).2.1]
    linarith only [mul_le_mul_of_nonneg_left ez yp.le,mul_le_mul_of_nonneg_left (mv u) yp.le,
      mr u,(c.nn u).2.2.2]
  · linarith only [mu v,dv,mul_le_mul_of_nonneg_right (upper v) (c.nn v).2.2.1]

#print axioms exclude
end Chain
end
end GlobalEnvZ.Area
