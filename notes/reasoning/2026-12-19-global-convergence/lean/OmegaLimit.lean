import LeanTheory.Design.EnvZUniform
import TauCeti.Topology.OmegaLimit
import Mathlib.Topology.Separation.CompletelyRegular

/-! # Topological restrictions on counterexamples to EnvZ convergence -/

namespace GlobalEnvZ
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Set Topology

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : ℝ → Fin 8 → ℝ}

/-- Any nonnegative forward solution has a connected limit set. If it does
not converge, its limit set must be uncountable. No rate ordering or
matching of the initial totals with the synthesis totals is required. -/
theorem omega_alternative (hm : 0 ≤ m) (hn : ∀ t, 0 ≤ t → 0 ≤ y t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) :
    IsConnected {x | MapClusterPt x atTop y} ∧
      ((∃ x, Tendsto y atTop (𝓝 x)) ∨ ¬ {x | MapClusterPt x atTop y}.Countable) := by
  obtain ⟨D,hD⟩ := Sensor.common_box k m E R hm {y 0} isCompact_singleton
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => E + D + (R + D))
  have hc : IsCompact K := isCompact_Icc
  have hy : ContinuousOn y (Ici 0) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hb : MapsTo y (Ici 0) K := fun t ht => (hD y rfl hn hd t ht).1
  have hev : ∀ᶠ t in atTop, y t ∈ K :=
    (eventually_ge_atTop 0).mono fun _ ht => hb ht
  obtain ⟨x,_,hx⟩ := hc.exists_mapClusterPt (tendsto_principal.mpr hev)
  refine ⟨⟨⟨x,hx⟩,TauCeti.isPreconnected_setOf_mapClusterPt_atTop hc hy hb⟩,?_⟩
  by_cases h : {z | MapClusterPt z atTop y}.Countable
  · obtain ⟨z,_,hz⟩ :=
      TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected
        hc hy hb h.isTotallyDisconnected (Set.Subset.refl _)
    exact .inl ⟨z,hz⟩
  · exact .inr h

#print axioms omega_alternative
end GlobalEnvZ
