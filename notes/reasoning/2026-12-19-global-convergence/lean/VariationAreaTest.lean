import VariationPeak
import VariationFixed
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

def areaField (k : Nine.Rates) (m E R : ℝ) (u : Pair) : Pair :=
  (velocity k m E R u.1,fderiv ℝ (velocity k m E R) u.1 u.2)

def transversePair (k : Nine.Rates) (m E R : ℝ) (u : Pair) :=
  envzCons u.2 = 0 ∧ ∀ c : ℝ, u.2 ≠ c • velocity k m E R u.1

theorem area_critical (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R))
    {F : Pair → ℝ} (hf : AreaTest k m E R F)
    (diff : ∀ u : Pair, u.1 ∈ S → transversePair k m E R u → DifferentiableAt ℝ F u) :
    ∃ u : Pair, u.1 ∈ S ∧ transversePair k m E R u ∧ fderiv ℝ F u (areaField k m E R u) = 0 := by
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  obtain ⟨x,v,τ,a⟩ := q.normal hk hm he hr h no stable
  obtain ⟨u,hu,mass,ne,b⟩ := q.peak hk hm he hr h no a hf
  refine ⟨u,hu,⟨mass,ne⟩,?_⟩
  have e : q.tangentFlow 0 u = u := by simp [Model.tangentFlow,Model.move]
  have p : HasDerivAt (fun t => q.tangentFlow t u) (areaField k m E R u) 0 := by
    have r := (q.physical hm h hu 0).2.prodMk (q.push_deriv hm h hu 0 u.2)
    rw [q.push_zero,ContinuousLinearMap.id_apply,show q.move 0 u.1 = u.1 by simp [Model.move]] at r
    exact r
  have d : HasDerivAt (fun t => F (q.tangentFlow t u)) (fderiv ℝ F u (areaField k m E R u)) 0 :=
    (diff _ hu ⟨mass,ne⟩).hasFDerivAt.comp_hasDerivAt_of_eq 0 p e.symm
  by_cases zero : F u = 0
  · have z : (fun t => F (q.tangentFlow t u)) = fun _ => (0:ℝ) := by
      funext t
      have j := b t
      rw [zero] at j
      nlinarith
    rw [z] at d
    exact d.unique (hasDerivAt_const _ _)
  have mx : IsLocalMax (fun t => F (q.tangentFlow t u)^2) 0 := by
    apply Eventually.of_forall
    intro t
    change F (q.tangentFlow t u)^2 ≤ F (q.tangentFlow 0 u)^2
    rw [e]; exact b t
  simpa [zero,e] using mx.hasDerivAt_eq_zero (d.pow 2)

theorem global_of_area_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ M ≥ m, Robust.good (k,M,E,R) ∨
      ∀ (S : Set Species), Minimal (invariant k M E R) S →
        (∀ x ∈ S, velocity k M E R x ≠ 0) →
        ∃ F, AreaTest k M E R F ∧ ∀ u : Pair, u.1 ∈ S → transversePair k M E R u →
          DifferentiableAt ℝ F u ∧ fderiv ℝ F u (areaField k M E R u) ≠ 0) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨M,_,T,mm,fail,_,min,no,_,_,above,_⟩ := fixed_obstruction hk hm he hr bad
  obtain ⟨F,hf,d⟩ := (cert M mm).resolve_left fail T min no
  obtain ⟨u,hu,tr,e⟩ := area_critical hk (hm.trans_le mm) he hr min.1 no above hf
    (fun u hu tr => (d u hu tr).1)
  exact (d u hu tr).2 e

#print axioms area_critical
#print axioms global_of_area_test
end
end GlobalEnvZ.Variation
