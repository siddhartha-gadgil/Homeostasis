import LeanTheory.Design.EnvZGrowth

namespace GlobalEnvZ

/-- Linear maximum on the unit interval, used for the two signed rows. -/
theorem segmentMax (d t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    d * t ≤ max d 0 := by
  rcases le_total d 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h ht).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_right h ht').trans (le_max_left _ _)

/-- At a maximal diameter, all top rows have the same derivative.
If row four is also at the top, the common undiluted drift is nonpositive. -/
theorem firstRowStrict (C D Q u₂ u₄ u₆ u₇ : ℝ)
    (hC : 0 < C) (hD : 0 ≤ D) (hQ : 0 < Q)
    (h₂ : u₂ ≤ 1) (h₄ : u₄ ≤ 1) (h₆ : u₆ ≤ 1) (h₇ : 0 ≤ u₇)
    (tie : u₄ = 1 → C * (u₄ - 1) + D * (u₂ - 1) - Q * (u₇ - u₆) ≤ 0) :
    C * (u₄ - 1) + D * (u₂ - 1) - Q * (u₇ - u₆) < Q := by
  rcases h₄.eq_or_lt with h | h
  · exact (tie h).trans_lt hQ
  · linarith only [mul_lt_mul_of_pos_left h hC,
      mul_le_mul_of_nonneg_left h₂ hD, mul_le_mul_of_nonneg_left h₆ hQ.le,
      mul_nonneg hQ.le h₇]

theorem seventhRowStrict (B K d u₁ u₄ u₅ u₆ : ℝ)
    (hB : 0 < B) (hK : 0 < K) (h₁ : 0 ≤ u₁) (h₄ : u₄ ≤ 1)
    (h₅ : u₅ ≤ 1) (h₆ : 0 ≤ u₆) (h₆' : u₆ ≤ 1)
    (tie : u₄ = 1 → B * (u₄ - u₁) + K * (u₅ - 1) + d * (1 - u₆) ≤ 0) :
    B * (u₄ - u₁) + K * (u₅ - 1) + d * (1 - u₆) < B + max d 0 := by
  rcases h₄.eq_or_lt with h | h
  · linarith only [tie h, hB, le_max_right d (0 : ℝ)]
  · have hd := segmentMax d (1 - u₆) (sub_nonneg.mpr h₆') (by linarith)
    linarith only [hd, mul_lt_mul_of_pos_left h hB,
      mul_nonneg hB.le h₁, mul_le_mul_of_nonneg_left h₅ hK.le]

/-- Paired exceptional rows, with lambda B abbreviated by B and
O + lambda A by K. The ties are consequences of the regular rows. -/
theorem pairedRowsStrict (B K C D Q d m u₂ u₄ u₅ u₆ : ℝ)
    (hK : 0 < K) (hC : 0 < C) (hD : 0 ≤ D) (hQ : 0 < Q)
    (h₂ : 0 ≤ u₂) (h₄ : 0 ≤ u₄) (h₄' : u₄ ≤ 1) (h₅ : u₅ ≤ 1)
    (h₆ : 0 ≤ u₆) (h₆' : u₆ ≤ 1)
    (hm : Q ≤ m) (hs : max (B-C) 0 + max (d+Q) 0 ≤ m)
    (top : u₅ = 1 → B*u₄ + K*(u₅-1) + d*(1-u₆) ≤ 0)
    (bot : u₄ = 0 → 0 ≤ C*u₄ + D*u₂ - Q*(1-u₆)) :
    B*u₄ + K*(u₅-1) + d*(1-u₆) - (C*u₄ + D*u₂ - Q*(1-u₆)) < m := by
  have hx := segmentMax (B-C) u₄ h₄ h₄'
  have hy := segmentMax (d+Q) (1-u₆) (sub_nonneg.mpr h₆') (by linarith)
  have hz := mul_nonneg hD h₂
  rcases h₅.eq_or_lt with h | h
  · rcases h₄.eq_or_lt with h' | h'
    · linarith only [top h, bot h'.symm, hm, hQ]
    · linarith only [top h, mul_pos hC h', hz, mul_nonneg hQ.le h₆, hm]
  · linarith only [mul_lt_mul_of_pos_left h hK, hx, hy, hz, hs]

end GlobalEnvZ

#print axioms GlobalEnvZ.firstRowStrict
#print axioms GlobalEnvZ.seventhRowStrict
#print axioms GlobalEnvZ.pairedRowsStrict
