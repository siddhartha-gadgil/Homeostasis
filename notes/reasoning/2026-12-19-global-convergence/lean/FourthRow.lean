import LeanTheory.Design.EnvZGrowth

namespace GlobalEnvZ

/-- Real part of (X - T) times conjugate (X - Q), with n = |X|.
Both comparison points lie in the closed fourth quadrant. -/
theorem fourthRowSign (x y n t b q d : ℝ)
    (hn : n^2 = x^2 + y^2) (hx : x ≤ n) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hnt : t < n) (hnq : q < n) :
    0 < (x - t) * (x - q) + (y + b) * (y + d) := by
  have h₁ := mul_pos (sub_pos.mpr hnt) (sub_pos.mpr hnq)
  have h₂ := mul_nonneg (sub_nonneg.mpr hx) (add_nonneg ht hq)
  have h₃ := mul_nonneg hy (add_nonneg hb hd)
  linarith only [hn, h₁, h₂, h₃, mul_nonneg hb hd]

#print axioms fourthRowSign

end GlobalEnvZ
