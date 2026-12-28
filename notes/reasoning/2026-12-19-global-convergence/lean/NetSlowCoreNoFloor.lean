import NetSlowCoreLocalSigns
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

theorem no_floor {hi : ℝ} (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 8*E ≤ hi → j 7 < δ → Cut.ClassGlobal j m E R := by
  obtain ⟨δ,pδ,sign⟩ := local_signs hk phi
  refine ⟨δ,pδ,?_⟩
  intro j hj eq E R m he hr hm hy cap small
  by_contra fail
  apply fail
  apply Cut.class_global hj he hr hm hy
  intro T hs hw
  by_contra ns
  obtain ⟨L,b,g,d,β,pl,proj,sgn,emb⟩ := sign j hj eq E R m he hr hm hy cap small fail T hs hw ns
  have steady (y : Species) (hy' : y ∈ T) : velocity j m E R y = 0 := by
    obtain ⟨z,hz,mem,dz⟩ := hs.lift y hy'
    have con : ∀ t, z t = z 0 := by
      by_contra nc
      have lt (a r : ℝ) (e : z a = z r) (l : a < r) : False :=
        nc (path_fixed hs mem dz (unrepeatable hj hs sgn emb mem dz l e))
      exact rigid hj he hr hm hs hw pl proj sgn emb mem dz
        (fun a r e => le_antisymm (le_of_not_gt (lt r a e.symm)) (le_of_not_gt (lt a r e)))
    have e : z = fun _ => z 0 := funext con
    have h := dz 0
    rw [hz] at h
    exact h.unique (by rw [e]; exact hasDerivAt_const _ _)
  exact ns (fun u hu v hv => stationary_unique hj he hr hm hs hw hu hv (steady u hu) (steady v hv))

#print axioms no_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore
