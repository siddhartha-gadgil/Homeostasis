import NetSlowCoreAbundantFiniteSign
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

namespace Ends
variable {g : Filter ℝ} {V D : Species → ℝ}

theorem cluster (hx : x ∈ pathBox P) (l : Filter ℝ) [l.NeBot] :
    ∃ (y : ℝ → Species) (g : Filter ℝ), g.NeBot ∧ g ≤ l ∧ Translate x y ∧
      ∀ s, Tendsto (fun n => x (n+s)) g (𝓝 (y s)) := by
  let X := fun n s => x (n+s)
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
  exact ⟨y,g,ng,inf_le_left,shift_rows hx (fun s => hy s trivial) (tendsto_pi_nhds.mp ty),
    tendsto_pi_nhds.mp ty⟩

def rises (V D : Species → ℝ) (x : ℝ → Species) :=
  ∀ s, ∃ p ≥ D (x s), HasDerivAt (fun t => V (x t)) p s

theorem slope_bound (d : rises V D x) {a b : ℝ} (lt : a < b) :
    ∃ t ∈ Ioo a b, (b-a)*D (x t) ≤ V (x b)-V (x a) := by
  choose r low der using d
  have c : Continuous (fun s => V (x s)) :=
    continuous_iff_continuousAt.mpr fun s => (der s).continuousAt
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ _ lt c.continuousOn (fun s _ => der s)
  have eq := (eq_div_iff (sub_pos.mpr lt).ne').mp e
  exact ⟨t,ht,by linarith only [eq,mul_le_mul_of_nonneg_left (low t) (sub_pos.mpr lt).le]⟩

theorem monotone (d : rises V D x) (nn : ∀ z ∈ hull x, 0 ≤ D z) :
    Monotone (fun s => V (x s)) := by
  intro a b le
  rcases le.eq_or_lt with eq|lt
  · rw [eq]
  obtain ⟨t,_,l⟩ := slope_bound d lt
  exact sub_nonneg.mp ((mul_nonneg (sub_pos.mpr lt).le
    (nn _ (subset_closure ⟨t,rfl⟩))).trans l)

end Ends
#print axioms Ends.cluster
#print axioms Ends.monotone
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
