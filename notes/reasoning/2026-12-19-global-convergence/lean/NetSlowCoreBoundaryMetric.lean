import NetSlowCoreBoundaryTangent
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.CRN Matrix Growth.Jacobian Robust

def unit : Set Species := Metric.sphere (0:Species) 1 ∩ {v | envzCons v = 0}

theorem compact_unit : IsCompact unit :=
  (isCompact_sphere _ _).inter_right (isClosed_eq envzCons.continuous_of_finiteDimensional
    continuous_const)

theorem normalize {v : Species} (h : envzCons v = 0) (n : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ unit := by
  refine ⟨?_,show envzCons (‖v‖⁻¹ • v) = 0 by rw [map_smul,h,smul_zero]⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_pos_iff.mpr n).ne']

theorem away (v) (hv : v ∈ unit) : v ≠ 0 := by
  intro z
  have e := hv.1
  simp [z] at e

theorem lower_form (P : Form) (h : ∀ v ∈ unit, 0 < quad P v) :
    ∃ a > (0:ℝ), ∀ v : Species, envzCons v = 0 → a*‖v‖^2 ≤ quad P v := by
  obtain ⟨a,pa,low⟩ : ∃ a > (0:ℝ), ∀ v ∈ unit, a ≤ quad P v := by
    by_cases ne : unit.Nonempty
    · obtain ⟨w,hw,mw⟩ := compact_unit.exists_isMinOn ne (continuous_quad P).continuousOn
      exact ⟨_,h w hw,fun _ hv => mw hv⟩
    exact ⟨1,one_pos,fun v hv => (ne ⟨v,hv⟩).elim⟩
  refine ⟨a,pa,?_⟩
  · intro v hv
    by_cases z : v = 0
    · simp [z,quad]
    have e : quad P (‖v‖⁻¹ • v) = quad P v / ‖v‖^2 := by
      simp only [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,div_eq_mul_inv,
        ← inv_pow]
      ring
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr z) 2)).mp
      ((low _ (normalize hv z)).trans_eq e)

theorem negative_form (P A : Form)
    (h : ∀ v ∈ unit, rate P A v < 0) :
    ∀ᶠ B in 𝓝 A, ∀ v : Species, envzCons v = 0 → v ≠ 0 → rate P B v < 0 := by
  have ev := uniform_near (x := A) compact_unit
    (fun q => rate P q.1 q.2) (rate_cont P) h
  filter_upwards [ev] with B hb v hv hn
  have neg : rate P B (‖v‖⁻¹ • v) < 0 := hb _ (normalize hv hn)
  have eq : rate P B (‖v‖⁻¹ • v) = ‖v‖⁻¹^2 * rate P B v := by
    simp only [rate,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  rw [eq] at neg
  exact neg_of_mul_neg_right neg (sq_nonneg _)

set_option maxHeartbeats 450000 in
theorem near_form (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ P : Form, ∃ a > (0:ℝ), (∀ v : Species, envzCons v = 0 → a*‖v‖^2 ≤ quad P v) ∧
    ∀ᶠ B in 𝓝 (full k m p), ∀ v : Species, envzCons v = 0 → v ≠ 0 → rate P B v < 0 := by
  obtain ⟨P,h⟩ := tangent_form hk hm hp
  obtain ⟨a,pa,low⟩ := lower_form P (fun v hv => (h v hv.2 (away v hv)).1)
  exact ⟨P,a,pa,low,negative_form P (full k m p) (fun v hv => (h v hv.2 (away v hv)).2)⟩

#print axioms near_form
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
