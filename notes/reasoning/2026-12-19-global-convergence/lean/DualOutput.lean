import DualGlobal
import LeanTheory.Design.EnvZCritical

namespace GlobalEnvZ.Priced.Dual
open LeanTheory LeanTheory.CRN LeanTheory.CRN.Design.Sensor
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Topology
open Equal (rates)
noncomputable section

theorem closed_output {b I J l E R : ℝ} (hb : 0 < b) (hi : 0 < I)
    (hj : 0 < J) (hl : 0 < l) (he : 0 < E) (hr : 0 < R) :
    ∃ z : Species, z 6 = min R (1/l) ∧
      ∀ y : ℝ → Species, 0 ≤ y 0 → envzCons (y 0) = ![E,R] →
        (1/l < R → y 0 ≠ Critical.corner E R) →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity (rates b I J l) 0 E R (y t)) t) →
        Tendsto y atTop (𝓝 z) := by
  have hp := Equal.pos hb hi hj hl
  rcases le_or_gt R (1/l) with low|high
  · have hy : R ≤ Growth.Y (rates b I J l) := by rwa [setpoint hl]
    obtain ⟨_,_,relax⟩ := Critical.critical_relaxation hp he hr hy
    refine ⟨Critical.corner E R,(min_eq_left low).symm,fun y hn ht _ hd => ?_⟩
    exact (relax y ht hd (fun t h => Forward.nonnegative (smooth_velocity _ _ _ _)
      (Sensor.inward _ _ _ _ hp le_rfl he hr) y hn t h (fun s hs => hd s hs.1))).1
  obtain ⟨z,_,_,hz,hs⟩ := closed_transfer hb hi hj hl he high
  refine ⟨z,hz.trans (min_eq_right high.le).symm,fun y hn ht exc hd =>
    hs.1 y ⟨hn,fun _ => ⟨ht,?_⟩⟩ hd⟩
  by_contra! h
  apply exc high
  have t0 := congrFun ht 0
  have t1 := congrFun ht 1
  simp [envzCons] at t0 t1
  change ∀ i, (0:ℝ) ≤ y 0 i at hn
  ext i
  fin_cases i <;> simp [Critical.corner] <;>
    linarith only [t0,t1,h.1,h.2,hn 0,hn 1,hn 2,hn 4,hn 5,hn 7]

#print axioms closed_output
end
end GlobalEnvZ.Priced.Dual
