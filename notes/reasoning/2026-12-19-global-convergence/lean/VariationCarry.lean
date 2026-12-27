import VariationTemporal
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)
variable (q : Model k E R (region m E R))

variable (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)

include hk hm he hr h no

theorem transport_cut {x : Species} (hx : x ∈ S) (t : ℝ) (z : Covector Species) :
    d.cut (q.pull x z t) = d.cut (q.pull x (d.cut z) t) := by
  apply ContinuousLinearMap.ext
  intro v
  exact (d.cut_apply z (q.preserve hk hm he hr h no (q.physical hm h hx t).1
    (d.into v) (-t))).symm

theorem nonzero_pull {x : Species} (hx : x ∈ S) (t : ℝ) {z : Covector Species}
    (hz : sensitive z) : d.cut (q.pull x z t) ≠ 0 := by
  obtain ⟨v,hv,ne⟩ := hz
  apply d.nonzero
  exact ⟨q.push t x v,q.preserve hk hm he hr h no hx hv t,by rwa [q.pairing_const]⟩

def weight (w : Species → ℝ) (u : Bundle) := w u.1 * ‖d.cut u.2‖ ^ 2

omit hk hm he hr h no in
theorem weight_cont {w : Species → ℝ} (cw : Continuous w) : Continuous (d.weight w) := by
  unfold weight cut
  fun_prop

theorem weight_scale (w : Species → ℝ) (u : Bundle) (hu : u.1 ∈ S)
    (hz : sensitive u.2) (t : ℝ) :
    d.weight w (q.liftFlow t u) =
    ‖d.cut u.2‖^2 * d.weight w (q.liftFlow t (u.1,d.unit u.2)) := by
  have eq : d.cut (q.pull u.1 (d.unit u.2) t) =
      ‖d.cut u.2‖⁻¹ • d.cut (q.pull u.1 u.2 t) := by
    rw [d.transport_cut q hk hm he hr h no hu t u.2]
    rfl
  simp only [weight,Model.liftFlow,eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  have p := norm_ne_zero_iff.mpr (d.nonzero hz)
  field_simp

theorem window_zero (w : Species → ℝ) (u : Bundle) (hu : u.1 ∈ S)
    (hz : ¬sensitive u.2) (t : ℝ) :
    q.window (d.weight w) t u = 0 := by
  have zero : d.cut u.2 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact Classical.byContradiction (fun ne => hz ⟨d.P v,d.into v,ne⟩)
  have a (s) : d.weight w (q.liftFlow s u) = 0 := by
    have e := d.transport_cut q hk hm he hr h no hu s u.2
    rw [zero] at e
    have b : d.cut (q.pull u.1 u.2 s) = 0 := e
    simp [weight,Model.liftFlow,b]
  simp [Model.window,a]

#print axioms weight_scale

theorem shift {w : Species → ℝ} (cw : Continuous w) (t : ℝ)
    {μ : Measure (d.normals k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ d.temporal q h, ∫ x, g x ∂μ = 0) :
    (∫ u, d.weight w (q.liftFlow t u.val) ∂μ) = ∫ u, d.weight w u.val ∂μ := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  have c := d.weight_cont cw
  have a : Continuous (fun u : d.normals k m E R S => d.weight w (q.liftFlow t u.val)) :=
    c.comp ((q.lift_cont t).comp continuous_subtypeVal)
  have b : Continuous (fun u : d.normals k m E R S => d.weight w u.val) :=
    c.comp continuous_subtypeVal
  rw [← sub_eq_zero,← integral_sub (a.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (b.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  let g : C(d.normals k m E R S,ℝ) :=
    ⟨fun u => d.weight w (q.liftFlow t u.val) - d.weight w u.val,a.sub b⟩
  refine ann g ⟨q.window (d.weight w) t,q.window_cont c t,
    fun u hu hz => d.window_zero q hk hm he hr h no w u hu hz t,?_⟩
  intro u hu hz _
  have r := q.window_deriv c t u
  have e := d.weight_scale q hk hm he hr h no w u hu hz
  have z := e 0
  rw [q.lift_zero,q.lift_zero] at z
  rw [e t,z,← mul_sub] at r
  exact r

#print axioms shift

end Projection
end
end GlobalEnvZ.Variation
