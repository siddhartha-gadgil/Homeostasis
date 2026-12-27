import NetSlowCorePlaneLimit
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

theorem plane_all (hk : ∀ i, 0 < k i) (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) →
      seven j = seven k → ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m →
      (m = 0 → Growth.Y j < R) → lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ →
      ¬ ClassGlobal j m E R →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
        PlaneBound S (K*j 7) ∧
        Topology.IsEmbedding (fun x : S => plane x) := by
  obtain ⟨ε,L,pe,pL,graph⟩ := plane_range hk phi
  obtain ⟨δ,pd,lim⟩ := plane_limit hk plo phi pe
  let P := poolSize k hi
  have pp : 0 < P := (growth_pools hk phi).1
  refine ⟨δ,L*(1/P+1),pd,by positivity,?_⟩
  intro j hj eq E R m he hr hm hy low cap small fail
  obtain ⟨rate,bd⟩ := lim j hj eq E R m he hr hm hy low cap small fail
  intro S hs hw
  have u : m ≤ 1/P*j 7 := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ pp,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left m (j 5*E)) pp.le).trans bd
  have proj : PlaneBound S (L*(1/P+1)*j 7) := by
    intro x hx y hy'
    apply (graph j hj eq E R m he hr hm cap rate S hs hw x hx y hy').trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left u pL.le]
  exact ⟨proj,plane_embedding hs proj⟩

theorem plane_failure (hk : ∀ i, 0 < k i) (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) →
      seven j = seven k → ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m →
      (m = 0 → Growth.Y j < R) → lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ →
      ¬ ClassGlobal j m E R →
      ∃ S, Core j m E R S ∧ (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) ∧
        ¬ S.Subsingleton ∧ PlaneBound S (K*j 7) ∧
        Topology.IsEmbedding (fun x : S => plane x) := by
  obtain ⟨δ,K,pδ,pK,run⟩ := plane_all hk plo phi
  refine ⟨δ,K,pδ,pK,?_⟩
  intro j hj eq E R m he hr hm hy low cap small fail
  have core : ∃ S, Core j m E R S ∧ (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) ∧
      ¬ S.Subsingleton := by
    by_contra! h
    exact fail (class_global hj he hr hm hy (fun s hs hw => h s hs hw))
  obtain ⟨S,hs,hw,nt⟩ := core
  exact ⟨S,hs,hw,nt,run j hj eq E R m he hr hm hy low cap small fail S hs hw⟩

#print axioms plane_all
#print axioms plane_failure
end SlowCore
end
end GlobalEnvZ.Crossing.Net
