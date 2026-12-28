import NetSlowCoreAbundantPath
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

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}



def pathBox (P : ℝ) : Set (ℝ → Species) :=
  {x | (∃ i, |x 0 i| = 1) ∧ ∀ i s t, |x s i| ≤ 1 ∧ |x s i-x t i| ≤ 10*P*|s-t|}

theorem path_compact (P : ℝ) : IsCompact (pathBox P) := by
  let cube : Set Species := univ.pi (fun _ => Icc (-1:ℝ) 1)
  have c : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have h : IsCompact (univ.pi (fun _ : ℝ => cube)) := isCompact_univ_pi (fun _ => c)
  apply h.of_isClosed_subset
  · have a : IsClosed {x : ℝ → Species | ∃ i, |x 0 i| = 1} := by
      rw [ofPred_exists]
      exact isClosed_iUnion_of_finite (fun i => isClosed_eq (by fun_prop) continuous_const)
    unfold pathBox
    simp only [ofPred_and,ofPred_forall]
    apply a.inter
    exact isClosed_iInter fun i => isClosed_iInter fun s => isClosed_iInter fun t =>
      (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
  intro x hx s _ i _
  exact abs_le.mp (hx.2 i s s).1

theorem path_cluster {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → ℝ → Species}
    (h : ∀ᶠ n in l, X n ∈ pathBox P) :
    ∃ y ∈ pathBox P, ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧
      ∀ t i, Tendsto (fun n => X n t i) f (𝓝 (y t i)) := by
  obtain ⟨y,hy,c⟩ := (path_compact P).exists_clusterPt (f := map X l)
    (le_principal_iff.mpr (mem_map.mpr h))
  have b : MapClusterPt y l X := c
  refine ⟨y,hy,l ⊓ comap X (𝓝 y),?_,inf_le_left,?_⟩
  · rw [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff] at b
    rwa [inf_comm]
  have t : Tendsto X (l ⊓ comap X (𝓝 y)) (𝓝 y) := tendsto_iff_comap.mpr inf_le_right
  exact fun s i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t s) i

#print axioms path_compact
#print axioms path_cluster
end
end GlobalEnvZ.Crossing.Net.SlowCore
