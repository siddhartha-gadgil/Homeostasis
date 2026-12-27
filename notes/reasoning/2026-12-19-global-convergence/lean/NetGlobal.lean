import NetStorage
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Flat Sensor

theorem global_of_storage (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cert : ∀ ε > (0:ℝ), ∃ F : Species → ℝ, Differentiable ℝ F ∧
      ∀ x : Species, 0 ≤ x → envzCons x = ![E,R] → velocity k m E R x ≠ 0 →
        (speed k m x)^2 ≤ fderiv ℝ F x (velocity k m E R x)+ε) :
    Robust.good (k,m,E,R) := by
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk hm he hr
  obtain ⟨ε,pe,fail⟩ := obstruction hk hm he hr hp
  obtain ⟨F,df,ineq⟩ := cert ε pe
  by_contra bad
  obtain ⟨T,min,no,_,dis⟩ := Area.obstruction hk hm he hr hp bad
  obtain ⟨core,x,hx⟩ := min.1
  obtain ⟨z,hz,mem,d⟩ := core.lift x hx
  have r : Run k m E R z := ⟨fun t _ => core.nonneg _ (mem t),fun t _ => d t⟩
  have b : ¬ Tendsto z atTop (𝓝 p) := by
    intro lim
    have ht : p ∈ T := core.compact.isClosed.mem_of_tendsto lim (Eventually.of_forall mem)
    exact no p ht (funext hp.2)
  obtain ⟨C,hC⟩ := core.compact.exists_bound_of_continuousOn df.continuous.continuousOn
  apply fail z r b (F ∘ z) C
  · exact Eventually.of_forall (fun t => (le_abs_self _).trans (hC _ (mem t)))
  exact Eventually.of_forall (fun t =>
    ⟨_,(df (z t)).hasFDerivAt.comp_hasDerivAt t (d t),
      ineq _ (core.nonneg _ (mem t)) (core.totals _ (mem t)) (no _ (mem t))⟩)

#print axioms global_of_storage
end
end GlobalEnvZ.Crossing.Net
