import NetSlowCoreBoundaryEnvelopeSum
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
namespace Envelope
variable {ι : Type} [Fintype ι]

variable {W : ι → Pair → ℝ}

theorem clear_energy (a : ∀ i, AreaTest k m E R (W i)) (b : ∀ i, Transverse.quadratic (W i))
    (d : ∀ i, ContDiff ℝ 1 (W i)) (n : ℕ) (u : Pair) :
    fderiv ℝ (energy W n) u (cleared k m E R u) =
    ((n:ℝ)+1) * speed k m E R u *
      ((∑ i, W i u ^ n * fderiv ℝ (W i) u (areaField k m E R u)) -
      2 * instant k m E R u * energy W n u) := by
  rw [energy_rate d]
  simp only [energy,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [area_formula (a i) (b i) (d i),pow_succ]
  ring

theorem log_energy (a : ∀ i, AreaTest k m E R (W i)) (b : ∀ i, Transverse.quadratic (W i))
    (d : ∀ i, ContDiff ℝ 1 (W i)) (n : ℕ) (u : Pair) {L : ℝ → ℝ}
    (l : HasDerivAt L (energy W n u)⁻¹ (energy W n u)) (p : 0 < energy W n u) :
    defect k m E R (fun v => L (energy W n v) / (2*((n:ℝ)+1))) u =
      speed k m E R u / (2 * energy W n u) *
        ∑ i, W i u ^ n * fderiv ℝ (W i) u (areaField k m E R u) := by
  have j := (l.div_const (2*((n:ℝ)+1))).hasFDerivAt.comp u
    ((smooth d n).differentiable one_ne_zero u).hasFDerivAt
  unfold defect
  rw [show fderiv ℝ (fun v => L (energy W n v) / (2*((n:ℝ)+1))) u = _ from j.fderiv]
  change _ + (fderiv ℝ (energy W n) u (cleared k m E R u) *
    ((energy W n u)⁻¹ / (2*((n:ℝ)+1)))) = _
  rw [clear_energy a b d]
  have e : 0 < (n:ℝ)+1 := by positivity
  field_simp
  ring

end Envelope
end Rim
#print axioms Rim.Envelope.log_energy
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
