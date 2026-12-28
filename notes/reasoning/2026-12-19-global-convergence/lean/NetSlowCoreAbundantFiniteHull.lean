import NetSlowCoreAbundantFiniteInterior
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

variable {y : ℝ → Species} {w : Species}

def hull (x : ℝ → Species) := closure (range x)

theorem hull_compact (hx : x ∈ pathBox P) : IsCompact (hull x) := by
  have k : IsCompact (univ.pi fun _ : Fin 8 => Icc (-1:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply k.of_isClosed_subset isClosed_closure
  apply closure_minimal _ k.isClosed
  rintro _ ⟨s,rfl⟩ i _
  exact abs_le.mp (hx.2 i s s).1

structure Translate (x y : ℝ → Species) : Prop where
  mem : ∀ s, y s ∈ hull x
  cont : Continuous y
  rows : ∀ U V : Species → ℝ, Continuous U → Continuous V →
    (∀ t, HasDerivAt (fun s => U (x s)) (V (x t)) t) →
    ∀ t, HasDerivAt (fun s => U (y s)) (V (y t)) t

theorem hull_cluster (hx : x ∈ pathBox P) (hw : w ∈ hull x) :
    ∃ (y : ℝ → Species) (g : Filter ℝ), g.NeBot ∧ y 0 = w ∧
      (∀ s, y s ∈ hull x) ∧ ∀ s, Tendsto (fun n => x (n+s)) g (𝓝 (y s)) := by
  let X := fun n s => x (n+s)
  let l := comap x (𝓝 w)
  have nl : l.NeBot := by
    unfold hull at hw
    rw [mem_closure_iff_clusterPt,ClusterPt,← Filter.map_top,← Filter.push_pull',map_neBot_iff] at hw
    simpa [l] using hw
  have k : IsCompact (univ.pi fun _ : ℝ => hull x) := isCompact_univ_pi fun _ => hull_compact hx
  obtain ⟨y,hy,c⟩ := k.exists_clusterPt (f := map X l)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n s _ =>
      subset_closure ⟨n+s,rfl⟩)))
  let g := l ⊓ comap X (𝓝 y)
  have ng : g.NeBot := by
    rw [ClusterPt,← Filter.push_pull',map_neBot_iff] at c
    unfold g
    rwa [inf_comm]
  have ty : Tendsto X g (𝓝 y) := tendsto_iff_comap.mpr inf_le_right
  have tw : Tendsto x g (𝓝 w) := tendsto_iff_comap.mpr inf_le_left
  refine ⟨y,g,ng,?_,fun s => hy s trivial,tendsto_pi_nhds.mp ty⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp ty 0) (by simpa [X] using tw)

#print axioms hull_cluster
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
