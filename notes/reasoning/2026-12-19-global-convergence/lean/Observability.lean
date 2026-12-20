import LeanTheory.Design.EnvZGrowth

namespace GlobalEnvZ

/-- Imaginary part of the scalar operator in the free-output estimate.
Here g and j are the real and imaginary parts of G, w is frequency,
and d is the squared modulus of the complex filter denominator. -/
theorem outputImaginary (g j A B m L K O w d : ℝ) (hg : 0 ≤ g) (hj : w ≤ j)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hO : 0 ≤ O) (hw : 0 ≤ w) (hd : 0 < d) :
    (A + B) * w ≤ g * (w + L * K * w / d) +
    j * (A + m + L * (m * (m + K) + w^2) / d) + B * w + B * O * L * w / d := by
  have hj' := hw.trans hj
  have H : 0 ≤ g * (w + L * K * w / d) +
      j * (m + L * (m * (m + K) + w^2) / d) + B * O * L * w / d := by positivity
  linarith only [H, mul_le_mul_of_nonneg_left hj hA]

/-- The sector of K = A G / (G + B) is inherited from G.
The common positive denominator is omitted. -/
theorem sectorPreserved (m w A B g j : ℝ) (hw : 0 ≤ w)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : m * j ≤ w * g) :
    m * (A * B * j) ≤ w * (A * (g^2 + j^2 + B * g)) := by
  have H : 0 ≤ w * A * (g^2 + j^2) := by positivity
  linarith only [H, mul_le_mul_of_nonneg_left h (mul_nonneg hA hB)]

/-- Strict phase sign in the constant transfer-complex case. -/
theorem transferImaginary (m w u v : ℝ) (hm : 0 ≤ m) (hw : 0 < w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : m * v ≤ w * u) :
    0 < w * (m^2 + w^2) + 2 * m * w * u + (w^2 - m^2) * v := by
  have H : 0 < w * (m^2 + w^2) + m * w * u + w^2 * v := by positivity
  linarith only [H, mul_le_mul_of_nonneg_left h hm]

/-- The nonlinear product splits into an exact derivative term,
a term for an increasing primitive, and a dissipative square. -/
theorem transferPair (p₀ r₀ O J v d : ℝ) :
    (p₀ - d) * (r₀ + O * J * v - d) * d =
    p₀ * r₀ * d + O * J * (p₀ * v * d) - (p₀ + (r₀ + O * J * v - d)) * d^2 := by
  ring

theorem primitiveSign (Q : ℝ → ℝ) (hQ : Monotone Q) (m v v' : ℝ) :
    0 ≤ (Q (m * v + v') - Q (m * v)) * v' := by
  rcases le_total 0 v' with h | h
  · exact mul_nonneg (sub_nonneg.mpr (hQ (le_add_of_nonneg_right h))) h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hQ (add_le_of_nonpos_right h))) h

end GlobalEnvZ

#print axioms GlobalEnvZ.outputImaginary
#print axioms GlobalEnvZ.sectorPreserved
#print axioms GlobalEnvZ.transferImaginary
#print axioms GlobalEnvZ.transferPair
#print axioms GlobalEnvZ.primitiveSign

namespace GlobalEnvZ

/-- The frozen dephosphorylation bound after centring y at R/2.
The constant 1/8 is independent of all kinetic coefficients. -/
theorem frozenSector (R a h : ℝ) (hR : 0 ≤ R) :
    R / 2 * (-a^2 + h * a) ≤ R / 8 * h^2 := by
  linarith only [mul_nonneg hR (sq_nonneg (2 * a - h))]

/-- The two linear-in-v terms have zero mean for v = g' / J. -/
theorem frozenTransfer (p q g v l : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hv : 0 < q + v) (he : q = p + (1 + l) * g) :
    (-l * g - v) * (1 / (q + v) - 1 / p) =
      l * (1 + l) * g^2 / (p * q) + (p + g) * v^2 / ((q + v) * q^2) +
      v * (l * g / q^2 - (1 / q - 1 / p)) := by
  field_simp
  rw [he]
  ring

end GlobalEnvZ

#print axioms GlobalEnvZ.frozenSector
#print axioms GlobalEnvZ.frozenTransfer
