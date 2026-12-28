import NetSlowCoreBoundaryMetric
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.CRN Matrix Robust

theorem minimum_gap {P : Form} {a r : ℝ} (pa : 0 < a) (pr : 0 < r)
    (low : ∀ v : Species, envzCons v = 0 → a*‖v‖^2 ≤ quad P v)
    {q : Robust.Params} (h : Robust.core q S) (out : p ∉ S)
    (tp : envzCons p = ![q.2.2.1,q.2.2.2]) (eq : Robust.field q p = 0)
    (neg : ∀ x, dist x p < r → ∀ v : Species, envzCons v = 0 → v ≠ 0 →
      Robust.rate P (linear q x p) v < 0) (x : Species) (hx : x ∈ S) :
    a*r^2 ≤ quad P (x-p) := by
  have c : Continuous (fun y => quad P (y-p)) :=
    (continuous_quad P).comp (continuous_id.sub continuous_const)
  obtain ⟨y,hy,my⟩ := h.compact.exists_isMinOn ⟨x,hx⟩ c.continuousOn
  have zero : envzCons (y-p) = 0 := by rw [map_sub,h.totals y hy,tp,sub_self]
  have far : r ≤ dist y p := by
    by_contra! close
    obtain ⟨z,hz,mz,dz⟩ := h.lift y hy
    have mn : IsLocalMin (fun t => quad P (z t-p)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hz]
      exact my (mz t)
    have d := mn.hasDerivAt_eq_zero (hasDerivAt_quad P ((dz 0).sub_const p))
    rw [hz] at d
    have e : Robust.rate P (linear q y p) (y-p) = 0 := by
      rw [Robust.rate,← chord,eq,sub_zero]
      exact d
    exact (neg y close _ zero (sub_ne_zero.mpr (fun a => out (a ▸ hy)))).ne e
  rw [dist_eq_norm] at far
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pr.le far 2) pa.le).trans
    ((low _ zero).trans (my hx))

#print axioms minimum_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
