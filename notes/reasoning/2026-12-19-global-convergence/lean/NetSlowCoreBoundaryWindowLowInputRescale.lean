import NetSlowCoreBoundaryWindowLowInputUnits
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

theorem recover_distance (ap : 0 < a) (dp : 0 < d) {y : ℝ → Species} {t : ℝ}
    (h : dist (speed a d y (t/d)) (a • x) < a*ε) : dist (y t) x < ε := by
  unfold speed at h
  rw [mul_div_cancel₀ _ dp.ne',distance_units ap] at h
  exact lt_of_mul_lt_mul_left h ap.le

theorem global_units (ap : 0 < a) (dp : 0 < d)
    (h : Cut.ClassGlobal (units k a d) (d*m) (a*E) (a*R)) : Cut.ClassGlobal k m E R := by
  obtain ⟨v,p,tv,_,attr,stab⟩ := h
  let x := a⁻¹ • v
  have ax : a • x = v := smul_inv_smul₀ ap.ne' v
  have px : Growth.PositiveSteady k m E R x := by
    refine ⟨fun i => mul_pos (inv_pos.mpr ap) (p.1 i),?_⟩
    have e : velocity (units k a d) (d*m) (a*E) (a*R) v = 0 := funext p.2
    rw [← ax,velocity_units ap] at e
    have z := (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left ap.ne')).resolve_left dp.ne'
    exact fun i => congrFun z i
  have tx : envzCons x = ![E,R] := by
    unfold x
    rw [map_smul,tv]
    funext i
    fin_cases i <;> simp [ap.ne']
  rw [← ax] at attr stab
  have uniform : ∀ A : Set Species, IsCompact A → (∀ z ∈ A, Sensor.admissible m E R z) →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → Species, y 0 ∈ A →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, T ≤ t → dist (y t) x < ε := by
    intro A hc adm ε ep
    have sc : Continuous (fun z : Species => a • z) := by fun_prop
    obtain ⟨T,nt,b⟩ := attr _ (hc.image sc)
      (by rintro _ ⟨z,hz,rfl⟩; exact start_units ap dp (adm z hz)) _ (mul_pos ap ep)
    refine ⟨T*d,mul_nonneg nt dp.le,?_⟩
    intro y hy dy t ht
    apply recover_distance ap dp
    apply b _ _ (speed_deriv ap dp dy) _ ((le_div_iff₀ dp).mpr ht)
    exact ⟨y 0,hy,by simp [speed]⟩
  refine ⟨x,px,tx,?_,uniform,?_⟩
  · intro y hy dy
    apply Metric.tendsto_atTop.mpr
    intro ε ep
    obtain ⟨T,_,b⟩ := uniform {y 0} isCompact_singleton (by simpa) ε ep
    exact ⟨T,b y rfl dy⟩
  intro ε ep
  obtain ⟨r,rp,b⟩ := stab _ (mul_pos ap ep)
  refine ⟨r/a,div_pos rp ap,?_⟩
  intro y hy ty near dy t ht
  apply recover_distance ap dp
  apply b _ _ _ _ (speed_deriv ap dp dy) _ (div_nonneg ht dp.le)
  · simp only [speed,mul_zero]
    exact fun i => mul_nonneg ap.le (hy i)
  · intro e
    simp only [speed,mul_zero]
    exact totals_units (ty ((mul_eq_zero.mp e).resolve_left dp.ne'))
  simp only [speed,mul_zero,distance_units ap]
  linarith only [(lt_div_iff₀ ap).mp near]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.global_units
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
