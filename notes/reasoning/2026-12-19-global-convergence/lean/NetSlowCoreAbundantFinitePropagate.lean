import NetSlowCoreAbundantFiniteMinimum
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

namespace Circuit
variable {U V : ℝ}

variable (g : Gains q U V)

theorem floor {u : Species → Fin 5 → ℝ} (pw : 1 ≤ P) (h : q ∈ rateBox P L)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hx : x ∈ pathBox P)
    (cu : Continuous u)
    (row : ∀ i, i ≠ 0 → ∀ t, HasDerivAt (fun s => capacity g i*u (x s) i)
      (-outgoing (weights g) (u (x t)) i) t)
    (low : ∀ z ∈ hull x, b ≤ u z 0) :
    ∀ z ∈ hull x, ∀ i, b ≤ u z i := by
  have c (i) : Continuous (fun z => u z i) := (continuous_apply i).comp cu
  have step (i) : ∃ z ∈ hull x, ∀ w ∈ hull x, u z i ≤ u w i := by
    obtain ⟨z,hz,l⟩ := (hull_compact hx).exists_isMinOn
      ⟨x 0,subset_closure ⟨0,rfl⟩⟩ (c i).continuousOn
    exact ⟨z,hz,fun _ hw => l hw⟩
  choose z hz m using step
  obtain ⟨i,_,mn⟩ := Finset.exists_min_image Finset.univ (fun j => u (z j) j) Finset.univ_nonempty
  have l (w) (hw : w ∈ hull x) (j) : u (z i) i ≤ u w j :=
    (mn j (Finset.mem_univ _)).trans (m j w hw)
  have eq : u (z i) 0 = u (z i) i := by
    apply descent (nonnegative g h hu hv) (chain g pw h) _ _ (l _ (hz i))
    intro j ne e
    have pc : 0 ≤ capacity g j := by
      fin_cases j
      · exact le_rfl
      · exact g.pz.le
      · exact g.pt.le
      · exact mul_nonneg hu g.pi.le
      exact mul_nonneg hv g.pj.le
    have cd : Continuous (fun w => -outgoing (weights g) (u w) j) := by
      unfold outgoing
      fun_prop
    exact neg_eq_zero.mp (stationary_min hx (hz i) pc (c j) cd (row j ne)
      (fun w hw => e.le.trans (l w hw j)))
  exact fun w hw j => (low _ (hz i)).trans (eq.le.trans (l w hw j))

end Circuit
#print axioms Circuit.floor
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
