import VariationFlow
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

theorem positive (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hs : Critical.Core k m E R S) (x : Species) (hx : x ∈ S) : ∀ i, 0 < x i := by
  have n := hs.nonneg x hx
  obtain ⟨z,hz,mz,dz⟩ := hs.lift x hx
  have force (i : Fin 8) (h : x i = 0 → 0 < velocity k m E R x i) : 0 < x i := by
    rcases (n i).eq_or_lt with e|e
    · have peak : IsLocalMin (fun t => z t i) 0 := by
        filter_upwards with t
        change z 0 i ≤ z t i
        rw [hz,← e]
        exact hs.nonneg _ (mz t) i
      have d := peak.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dz 0) i)
      rw [hz] at d
      exact ((h e.symm).ne' d).elim
    exact e
  have b (i j) := mul_nonneg (hk i).le (n j)
  have a1 : 0 < x 1 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [b 0 0,b 3 2,b 7 5,mul_pos hm he]
  have a4 : 0 < x 4 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [b 10 7,b 6 5,mul_pos hm hr]
  have a0 : 0 < x 0 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [b 9 7,b 10 7,mul_pos (hk 1) a1]
  have a2 : 0 < x 2 := by
    apply force; intro e; simp [velocity,envz_field,e]
    exact mul_pos (hk 2) a1
  have a3 : 0 < x 3 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [mul_pos (hk 4) a2,b 6 5]
  have a5 : 0 < x 5 := by
    apply force; intro e; simp [velocity,envz_field,e]
    exact mul_pos (mul_pos (hk 5) a3) a4
  have a6 : 0 < x 6 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [b 9 7,mul_pos (hk 7) a5]
  have a7 : 0 < x 7 := by
    apply force; intro e; simp [velocity,envz_field,e]
    exact mul_pos (mul_pos (hk 8) a0) a6
  intro i
  fin_cases i <;> norm_num <;> assumption

#print axioms positive
end
end GlobalEnvZ.Variation
