import NetSlowCoreBoundaryEightNoise
import Mathlib.Dynamics.Ergodic.Conservative
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Critical Sensor
namespace Eight
variable {z : ℝ → Species}

theorem recurrent (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (o : Orbit k m E R z) (r : MapClusterPt (z 0) atTop z)
    (n : velocity k m E R (z 0) ≠ 0) : ∃ p, Failure k m E R p z := by
  have f (e : m = 0) : z 0 ≠ corner E R := by
    intro q
    apply n
    rw [q,e]
    funext i
    fin_cases i <;> norm_num [velocity,envz_field,corner]
  have hy : m = 0 → Growth.Y k < R := by
    intro e
    subst m
    by_contra! l
    exact f rfl (corner_only hk he hr l (orbit_core o) _ r)
  obtain ⟨p,hp,tp⟩ := steady hk hm he hr hy
  refine ⟨p,⟨hk,hm,he,hr⟩,hy,hp,tp,allowed (k := k) (o.mem 0 le_rfl) ?_,fun t ht => (o t ht).2.2,?_⟩
  · intro e
    have a := o.mem 0 le_rfl
    exact lt_of_le_of_ne (Critical.lower hk _ a.1).1 (fun l => f e (W_zero hk _ a.1 a.2 l.symm))
  intro l
  apply n
  obtain ⟨ψ,b,d⟩ := r.exists_seq_tendsto
  rw [tendsto_nhds_unique b (l.comp d)]
  exact funext hp.2

end Eight
#print axioms Eight.recurrent
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
