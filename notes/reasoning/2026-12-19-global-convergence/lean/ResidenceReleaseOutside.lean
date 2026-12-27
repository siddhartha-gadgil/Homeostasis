import ResidenceReleaseFamily
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

theorem release_outside {u M : ℝ} (hu : 0 < u) (hs : u ≤ 0.00001)
    (hm : 0 < M) (ht : 1 ≤ M*delay (releaseRates u)) :
    ¬ independentTest (releaseRates u) 8.4 M := by
  have hz : 0 < 0.0002-u := by linarith
  have hz2 : 0 < 1-5000*u := by linarith
  have hz3 : 0 < 1/5000-u := by linarith
  have t : 8.49*delay (releaseRates u) ≤ 1 := by
    norm_num [delay,releaseRates,releaseATP]
    field_simp
    linarith
  have g : 8.49 ≤ M := by
    linarith only [mul_le_mul_of_nonneg_left t hm.le,mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8.49)]
  intro h
  let k := releaseRates u
  let K := k 9+k 10
  let H := k 8*8.4
  let S := (K+H)/(k 0*K)
  let P := H*k 10/(k 0*K)
  have hk : ∀ i, 0 < k i := (release_family hu hs).1
  have pk : 0 < K := add_pos (hk 9) (hk 10)
  have ph : 0 < H := mul_pos (hk 8) (by norm_num)
  have ps : 0 < S := div_pos (add_pos pk ph) (mul_pos (hk 0) pk)
  have bad : P+8.49*S+((k 10+8.49)/K-1) ≤ 2.1 := by
    apply le_trans _ h.2
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right g ps.le))
      ((sub_le_sub (div_le_div_of_nonneg_right (add_le_add_right g _) pk.le) (le_refl 1)).trans
        (le_max_right _ _))
  norm_num [P,S,H,K,k,releaseRates] at bad
  field_simp at bad
  linarith

theorem release_unbounded (L : ℝ) : ∃ u : ℝ, 0 < u ∧ u ≤ 0.00001 ∧
    L*releaseState u 0 < releaseState u 7 ∧ Cut.ClassGlobal (releaseRates u) 1 1 35 := by
  obtain ⟨u,hu,h⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 0.00001)
    (show 0 < 0.0001/(|L|+1) by positivity))
  obtain ⟨hs,hb⟩ := lt_min_iff.mp h
  refine ⟨u,hu,hs.le,?_,(release_family hu hs.le).2.2.2.2.2.2⟩
  change L*u < 0.0001
  linarith only [(lt_div_iff₀ (by positivity : 0 < |L|+1)).mp hb,hu,
    mul_le_mul_of_nonneg_right (le_abs_self L) hu.le]

#print axioms release_outside
#print axioms release_unbounded
end
end GlobalEnvZ.Residence
