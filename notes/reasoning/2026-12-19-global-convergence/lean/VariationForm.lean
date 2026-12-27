import VariationMaximum
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Projection
variable (d : Projection)
variable (q : Model k E R (region m E R))

def Form (G : Covector Species → ℝ) :=
  Continuous G ∧ (∀ z, G (d.cut z) = G z) ∧ (∀ r : ℝ, ∀ z, G (r • z) = r^2 * G z)

variable (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
include hk hm he hr h no

theorem scale_form {G : Covector Species → ℝ} (aG : Form d G) (u : Bundle) (hu : u.1 ∈ S)
    (hz : sensitive u.2) (t : ℝ) :
    G (q.liftFlow t u).2 = ‖d.cut u.2‖^2 * G (q.liftFlow t (u.1,d.unit u.2)).2 := by
  have eq : d.cut (q.pull u.1 (d.unit u.2) t) =
      ‖d.cut u.2‖⁻¹ • d.cut (q.pull u.1 u.2 t) := by
    rw [d.transport_cut q hk hm he hr h no hu t u.2]
    rfl
  have p := norm_ne_zero_iff.mpr (d.nonzero hz)
  simp only [Model.liftFlow]
  rw [← aG.2.1 (q.pull _ (d.unit _) _),eq,aG.2.2,aG.2.1]
  field_simp

theorem zero_form {G : Covector Species → ℝ} (aG : Form d G) (u : Bundle) (hu : u.1 ∈ S)
    (hz : ¬sensitive u.2) (t : ℝ) : q.window (fun u => G u.2) t u = 0 := by
  have zero : d.cut u.2 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact Classical.byContradiction (fun ne => hz ⟨d.P v,d.into v,ne⟩)
  have a (s) : G (q.liftFlow s u).2 = 0 := by
    have e := d.transport_cut q hk hm he hr h no hu s u.2
    rw [zero] at e
    have b : d.cut (q.liftFlow s u).2 = 0 := e
    rw [← aG.2.1,b]
    simpa using aG.2.2 0 0
  simp [Model.window,a]

theorem shift_form {G : Covector Species → ℝ} (aG : Form d G) (t : ℝ)
    {μ : Measure (d.normals k m E R S)} [IsProbabilityMeasure μ]
    (ann : ∀ g ∈ d.temporal q h, ∫ x, g x ∂μ = 0) :
    (∫ u, (fun u : Bundle => G u.2) (q.liftFlow t u.val) ∂μ) = ∫ u, (fun u : Bundle => G u.2) u.val ∂μ := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) h.1.compact)
  have c : Continuous (fun u : Bundle => G u.2) := aG.1.comp continuous_snd
  have a : Continuous (fun u : d.normals k m E R S => (fun u : Bundle => G u.2) (q.liftFlow t u.val)) :=
    c.comp ((q.lift_cont t).comp continuous_subtypeVal)
  have b : Continuous (fun u : d.normals k m E R S => (fun u : Bundle => G u.2) u.val) :=
    c.comp continuous_subtypeVal
  rw [← sub_eq_zero,← integral_sub (a.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (b.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  let g : C(d.normals k m E R S,ℝ) :=
    ⟨fun u => (fun u : Bundle => G u.2) (q.liftFlow t u.val) - (fun u : Bundle => G u.2) u.val,a.sub b⟩
  refine ann g ⟨q.window ((fun u : Bundle => G u.2)) t,q.window_cont c t,
    fun u hu hz => d.zero_form q hk hm he hr h no aG u hu hz t,?_⟩
  intro u hu hz _
  have r := q.window_deriv c t u
  have e := d.scale_form q hk hm he hr h no aG u hu hz
  have z := e 0
  rw [q.lift_zero,q.lift_zero] at z
  rw [e t,z,← mul_sub] at r
  exact r

#print axioms shift_form

end Projection
end
end GlobalEnvZ.Variation
