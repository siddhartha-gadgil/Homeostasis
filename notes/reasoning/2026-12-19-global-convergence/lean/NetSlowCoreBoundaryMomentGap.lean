import NetSlowCoreBoundaryEdgeSpread
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable {D : Set Robust.Params}

def Gap (k : Nine.Rates) (m E R : ℝ) (S : Set Species)
    (μ : Measure (liftSet k m E R S)) (δ : ℝ) :=
  ∀ i a, δ * (∫ u, speed k m E R u.val ∂μ) ≤
    ∫ u, speed k m E R u.val * deviation i a u.val.1 ∂μ

theorem uniform_gap (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ δ > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species}
      {z : ℝ → Species} {S : Set Species} {μ : Measure (liftSet k m E R S)},
      (k,m,E,R) ∈ D → Failure k m E R p z → Edge k m E R p S →
      MomentLaw k m E R S μ → Gap k m E R S μ δ := by
  obtain ⟨T,e,pe,test⟩ := edge_spread hc hv
  refine ⟨e/(1+T.card),by positivity,?_⟩
  intro k m E R p z S μ hd fail h law i a
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  let X := liftSet k m E R S
  let : CompactSpace X := isCompact_iff_compactSpace.mp (lift_compact h.minimal.1.1.compact)
  have : IsProbabilityMeasure μ := law.1
  let w := fun u : X => speed k m E R u.val
  let f := fun u : X => w u * deviation i a u.val.1
  let g := fun t (u : X) => w u * deviation i a (q.move t u.val.1)
  have cw : Continuous w := continuous_speed.comp continuous_subtypeVal
  have cp : ContDiff ℝ 1 (deviation i a) := by unfold deviation; fun_prop
  have cf : Continuous f := cw.mul (cp.continuous.comp continuous_subtypeVal.fst)
  have it (t) (_ : t ∈ T) : Integrable (g t) μ := by
    have c : Continuous (g t) := cw.mul (cp.continuous.comp
      (q.move_regular.continuous.comp (f := fun u : X => (t,u.val.1))
        (continuous_const.prodMk continuous_subtypeVal.fst)))
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have inv (t) (_ : t ∈ T) : (∫ u, g t u ∂μ) = ∫ u, f u ∂μ :=
    base_mean q fail.par.2.1 h law _ cp t
  have fi := cf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have j : (∫ u, e * w u ∂μ) ≤ ∫ u, f u + ∑ t ∈ T, g t u ∂μ := by
    apply integral_mono ((cw.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul e) (fi.add (integrable_finsetSum _ it))
    intro u
    have pos : 0 < w u := size_pos (h.nonzero _ u.property.1)
    have y := mul_le_mul_of_nonneg_left (test hd fail h q _ u.property.1 i a) pos.le
    rw [mul_add,Finset.mul_sum,mul_comm (w u) e] at y
    exact y
  rw [integral_const_mul,integral_add fi (integrable_finsetSum _ it),integral_finsetSum _ it,
    Finset.sum_congr rfl inv,Finset.sum_const,nsmul_eq_mul] at j
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (1:ℝ)+T.card)).mpr
  change e * (∫ u, w u ∂μ) ≤ (∫ u, f u ∂μ)*(1+T.card)
  linarith only [j]

end Rim
#print axioms Rim.uniform_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
