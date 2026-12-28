import NetSlowCoreBindSpeed
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

theorem primitive_rate {i : Fin 8} {h : ℝ → ℝ} (ch : Continuous h) :
    ∃ F : Species → ℝ, ContDiff ℝ 1 F ∧
      ∀ x, rate k m E R F x = h (x i)*velocity k m E R x i := by
  let G := fun b => ∫ s in (0:ℝ)..b, h s
  have d (r : ℝ) : HasDerivAt G (h r) r :=
    intervalIntegral.integral_hasDerivAt_right (ch.intervalIntegrable 0 r)
      (ch.stronglyMeasurableAtFilter _ _) ch.continuousAt
  have cg : ContDiff ℝ 1 G := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun t => (d t).differentiableAt, (show deriv G = h from funext fun t =>
      (d t).deriv).symm ▸ ch⟩
  let L := (ContinuousLinearMap.proj i : Species →L[ℝ] ℝ)
  refine ⟨G ∘ L,cg.comp L.contDiff,?_⟩
  intro x
  unfold rate
  rw [fderiv_comp x (d (L x)).differentiableAt L.differentiableAt,
    (d (L x)).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,L.hasFDerivAt.fderiv]
  simp [L,mul_comm]

theorem mean_compare (st : Stationary k m μ) {F U V : Species → ℝ} (cf : ContDiff ℝ 1 F)
    (cu : Continuous U) (cv : Continuous V) (h : ∀ x ∈ pool E R, U x+rate k m E R F x ≤ V x) :
    (∫ x, U x.val ∂μ) ≤ ∫ x, V x.val ∂μ := by
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  have int {g : Species → ℝ} (c : Continuous g) : Integrable (fun x => g x.val) μ :=
    (c.comp continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := integral_mono ((int cu).add (int (rate_cont (k := k) (m := m) (E := E) (R := R) cf)))
    (int cv) (fun x => h x.val x.property)
  simp only [Pi.add_apply] at e
  rw [integral_add (int cu) (int (rate_cont cf)),st F cf,add_zero] at e
  exact e

def demand (x p : Species) := (mobile x-mobile p)^2+(Cut.total x-Cut.total p)^2

theorem transfer_storage (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hv : v ∈ pool E R)
    (steady : velocity k m E R v 5 = 0) :
    ∃ F : Species → ℝ, ContDiff ℝ 1 F ∧ ∀ x ∈ pool E R,
      (k 7*(x 5-v 5))^2+rate k m E R F x ≤ 53*(speed k E R)^2*demand x v := by
  obtain ⟨h,ch,run⟩ := bind_gain (J := k 7) (B := k 5*(R+E)) (add_pos (hk 6) (hk 7))
    hm (hk 5) (hv.1 3) (hv.1 4)
  obtain ⟨F,cf,df⟩ := primitive_rate (k := k) (m := m) (E := E) (R := R) (i := 5)
    (h := fun s => h (s-v 5)) (ch.comp (continuous_id.sub continuous_const))
  refine ⟨F,cf,?_⟩
  intro x hx
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
  have p : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun hv.2 1
  have ep : v 3-(x 5-v 5)-(mobile x-mobile v) = x 3 := by
    unfold mobile
    linarith only [a,p]
  have er : v 4-(x 5-v 5)-(Cut.total x-Cut.total v) = x 4 := by
    unfold Cut.total
    linarith only [r,s]
  rw [df]
  unfold speed demand
  refine run _ _ _ _ (by rw [ep]; exact hx.1 3) (by rw [er]; exact hx.1 4) ?_ ?_
  · rw [er]
    apply mul_le_mul_of_nonneg_left _ (hk 5).le
    have xx : ∀ i, 0 ≤ x i := hx.1
    have vv : ∀ i, 0 ≤ v i := hv.1
    linarith only [p,r,xx 5,xx 6,xx 7,vv 0,vv 1,vv 2,vv 5,vv 7]
  rw [ep,er]
  simp [velocity,envz_field] at steady ⊢
  linarith only [steady]

theorem transfer_mean (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hv : v ∈ pool E R)
    (steady : velocity k m E R v 5 = 0) (st : Stationary k m μ) :
    (∫ x, (k 7*(x.val 5-v 5))^2 ∂μ) ≤ 53*(speed k E R)^2 * ∫ x, demand x.val v ∂μ := by
  obtain ⟨F,cf,h⟩ := transfer_storage hk hm hv steady
  rw [← integral_const_mul]
  exact mean_compare st cf (by fun_prop) (by unfold demand mobile Cut.total; fun_prop) h

#print axioms transfer_storage
#print axioms transfer_mean
end
end GlobalEnvZ.Crossing.Net.SlowCore
