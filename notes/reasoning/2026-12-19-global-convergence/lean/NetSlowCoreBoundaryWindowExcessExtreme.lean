import NetSlowCoreBoundaryWindowExcessStrong
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Excess
variable {q M : ℝ}

def Box (S : Set Species) (v : Species) (M : ℝ) :=
  ∀ u ∈ S, ∀ i, |coord (u-v) i| ≤ M*weights 110 i

theorem at_extreme (c : Core k m E R S) (hu : u ∈ S) {F : Species → ℝ}
    (cont : Continuous F) (der : ∀ (g : ℝ → Species) (w : Species), HasDerivAt g w 0 →
      HasDerivAt (fun t => F (g t)) (F w) 0) (v : Species) :
    ∃ z ∈ S, F (velocity k m E R z) = 0 ∧ |F u-F v| ≤ |F z-F v| := by
  obtain ⟨z,hz,bd⟩ := c.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun x => |F x-F v|) by fun_prop).continuousOn
  refine ⟨z,hz,?_,bd hu⟩
  obtain ⟨g,hg,mem,dg⟩ := c.lift z hz
  have loc : IsLocalMax (fun t => (F (g t)-F v)^2) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact sq_le_sq.mpr (bd (mem t))
  have a := (der g _ (dg 0)).sub_const (F v)
  by_cases eq : F z-F v = 0
  · have lc : IsLocalMax (fun t => F (g t)-F v) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg,eq]
      have b : |F (g t)-F v| ≤ |F z-F v| := bd (mem t)
      rw [eq,abs_zero] at b
      exact (le_abs_self _).trans b
    have e := lc.hasDerivAt_eq_zero a
    rwa [hg] at e
  have e := loc.hasDerivAt_eq_zero (a.pow 2)
  simpa [hg,eq] using e

theorem output (tv : envzCons v = ![E,R]) (tu : envzCons u = ![E,R]) :
    u 6-v 6 = coord (u-v) 1-coord (u-v) 3 := by
  have a := congrFun tv 1
  have b := congrFun tu 1
  simp [envzCons,coord] at a b ⊢
  linarith

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.at_extreme
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
