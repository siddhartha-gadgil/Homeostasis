import VariationAverage
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)

def energy (w : Species → ℝ) (v : Species) (u : Bundle) : ℝ :=
  w u.1 * (u.2 v)^2

def rate (k : Nine.Rates) (m E R : ℝ) (w : Species → ℝ) (v : Species) (u : Bundle) : ℝ :=
  fderiv ℝ w u.1 (velocity k m E R u.1) * (u.2 v)^2 -
    2*w u.1*u.2 v*u.2 (fderiv ℝ (velocity k m E R) u.1 v)

theorem energy_test {w : Species → ℝ} (hw : ContDiff ℝ 1 w) {v : Species}
    (hv : envzCons v = 0) : Test (energy w v) := by
  have a : ContDiff ℝ 1 (energy w v) := by unfold energy; fun_prop
  refine ⟨a.continuous,fun u _ => a.differentiable (by norm_num) u,?_⟩
  intro u no
  have e : u.2 v = 0 := Classical.byContradiction fun ne => no ⟨v,hv,ne⟩
  simp [energy,e]

theorem rate_cont (k : Nine.Rates) (m E R : ℝ) {w : Species → ℝ}
    (hw : ContDiff ℝ 1 w) (v : Species) : Continuous (rate k m E R w v) := by
  have a := hw.continuous_fderiv (by norm_num)
  have f := Sensor.smooth_velocity k m E R
  have b := f.continuous_fderiv (by norm_num)
  unfold rate
  fun_prop

theorem rate_eq (k : Nine.Rates) (m E R : ℝ) {w : Species → ℝ}
    (hw : ContDiff ℝ 1 w) (v : Species) (u : Bundle) :
    fderiv ℝ (energy w v) u (coupled k m E R u) = rate k m E R w v u := by
  have a := ((hw.differentiable (by norm_num) u.1).hasFDerivAt.comp u
    (ContinuousLinearMap.fst ℝ Species (Covector Species)).hasFDerivAt)
  have b := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u
    (ContinuousLinearMap.snd ℝ Species (Covector Species)).hasFDerivAt
  have e := (a.mul (b.pow 2)).fderiv
  refine (DFunLike.congr_fun e (coupled k m E R u)).trans ?_
  simp [coupled,rate]
  ring

#print axioms rate_eq

theorem scaled_rate (k : Nine.Rates) (m E R : ℝ) (w : Species → ℝ)
    {v : Species} (hv : envzCons v = 0) (u : Bundle) (hz : sensitive u.2) :
    rate k m E R w v u = ‖d.cut u.2‖ ^ 2 * rate k m E R w v (u.1,d.unit u.2) := by
  have a (s : Species) (hs : envzCons s = 0) :
      d.unit u.2 s = ‖d.cut u.2‖⁻¹ * u.2 s :=
    congrArg (fun y => ‖d.cut u.2‖⁻¹ * y) (d.cut_apply u.2 hs)
  have p := norm_ne_zero_iff.mpr (d.nonzero hz)
  simp only [rate,a v hv,a _ (linear_mass k m E R u.1 v hv)]
  field_simp

theorem quadratic (h : invariant k m E R S)
    (all : ∀ F, Test F → CriticalPoint k m E R S F) :
    ∃ μ : Measure (d.normals k m E R S), IsProbabilityMeasure μ ∧
      ∀ w : Species → ℝ, ContDiff ℝ 1 w → ∀ v : Species, envzCons v = 0 →
        ∫ u, rate k m E R w v u.val ∂μ = 0 := by
  obtain ⟨μ,prob,b⟩ := d.common h all
  refine ⟨μ,prob,?_⟩
  intro w hw v hv
  let g : C(d.normals k m E R S,ℝ) :=
    ⟨fun u => rate k m E R w v u.val,(rate_cont k m E R hw v).comp continuous_subtypeVal⟩
  refine b g ⟨energy w v,energy_test hw hv,?_⟩
  intro u _ hz _
  exact (rate_eq k m E R hw v u).trans (d.scaled_rate k m E R w hv u hz)

#print axioms quadratic

end Projection
end
end GlobalEnvZ.Variation
