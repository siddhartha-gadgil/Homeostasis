import VariationScale
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

abbrev Coordinates := Fin 8 → Fin 8 → ℝ

def lifted (k : Nine.Rates) (m E R : ℝ) (P : Species × Coordinates → ℝ) (u : Pair) :=
  P (u.1,minor (velocity k m E R u.1) u.2)

def homogeneous (P : Species × Coordinates → ℝ) :=
  ∀ (x : Species) (a : Coordinates) (r : ℝ), P (x,r • a) = r^2 * P (x,a)

theorem lift_test {P : Species × Coordinates → ℝ} (d : ContDiff ℝ 1 P) (p : homogeneous P) :
    AreaTest k m E R (lifted k m E R P) ∧ ContDiff ℝ 1 (lifted k m E R P) ∧
    quadratic (lifted k m E R P) := by
  have cv : ContDiff ℝ 1 (velocity k m E R) := (Sensor.smooth_velocity k m E R).of_le (by norm_num)
  have df : ContDiff ℝ 1 (lifted k m E R P) := by
    unfold lifted minor
    fun_prop
  refine ⟨⟨df.continuous,?_,?_⟩,df,?_⟩
  · intro x
    have z : minor (velocity k m E R x) 0 = 0 := by ext i j; simp [minor]
    simpa [lifted,z] using p x 0 0
  · intro x v c
    have e : minor (velocity k m E R x) (v-c • velocity k m E R x) =
        minor (velocity k m E R x) v := by ext i j; simp [minor]; ring
    simp only [lifted,e]
  intro x w r
  have e : minor (velocity k m E R x) (r • w) = r • minor (velocity k m E R x) w := by
    ext i j; simp [minor]; ring
  simp only [lifted,e]
  exact p _ _ _

theorem moments (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ μ : Measure (sectionSet k m E R S), IsProbabilityMeasure μ ∧
      ∀ P, ContDiff ℝ 1 P → homogeneous P →
        ∫ u, fderiv ℝ (lifted k m E R P) u.val (areaField k m E R u.val) ∂μ = 0 := by
  obtain ⟨μ,pr,b⟩ := common hk hm he hr h no stable
  refine ⟨μ,pr,fun P d p => ?_⟩
  obtain ⟨a,df,q⟩ := lift_test (k := k) (m := m) (E := E) (R := R) d p
  have cf := df.continuous_fderiv (by norm_num)
  have cv := Sensor.smooth_velocity k m E R
  have cd := cv.continuous_fderiv (by norm_num)
  have vf := cv.continuous
  let g : C(sectionSet k m E R S,ℝ) :=
    ⟨fun u => fderiv ℝ (lifted k m E R P) u.val (areaField k m E R u.val),
      by unfold areaField; fun_prop⟩
  exact b g (gradient_mem hm h no a df q g (fun _ => rfl))

#print axioms moments

theorem global_of_cover (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∀ (T : Set Species) (h : Minimal (invariant k M E R) T)
        (no : ∀ x ∈ T, velocity k M E R x ≠ 0),
        ∀ u : sectionSet k M E R T, ∃ g ∈ gradients h.1 no, 0 ≤ g ∧ 0 < g u) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨M,_,T,mm,fail,_,min,no,_,_,above,_⟩ := fixed_obstruction hk hm he hr bad
  let := isCompact_iff_compactSpace.mp (compact (k := k) (m := M) (E := E) (R := R) min.1.1.compact)
  obtain ⟨μ,pr,b⟩ := common hk (hm.trans_le mm) he hr min.1 no above
  obtain ⟨u,hu⟩ := Measure.nonempty_support (μ := μ) (by exact NeZero.ne _)
  obtain ⟨g,hg,nn,pos⟩ := (cert M mm).resolve_left fail T min no u
  have ae := (integral_eq_zero_iff_of_nonneg nn
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp (b g hg)
  exact pos.ne' (Measure.support_subset_of_isClosed (isClosed_eq g.continuous continuous_const) ae hu)

#print axioms global_of_cover
end Transverse
end
end GlobalEnvZ.Variation
