import NetSlowCoreRigidity
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem slow_global (hk : ∀ i, 0 < k i) {lo hi : ℝ} (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ →
      Cut.ClassGlobal j m E R := by
  obtain ⟨δ,b,g,d,β,pδ,_,_,_,_,sign⟩ := sign_all hk plo phi
  obtain ⟨ε,L,pe,pl,plane⟩ := plane_all hk plo phi
  obtain ⟨η,pη,run⟩ := no_returns hk plo phi
  refine ⟨min δ (min ε η),lt_min pδ (lt_min pe pη),?_⟩
  intro j hj eq E R m he hr hm hy low cap small
  rw [lt_min_iff,lt_min_iff] at small
  by_contra fail
  apply fail
  apply Cut.class_global hj he hr hm hy
  intro T hs hw
  obtain ⟨sgn,emb⟩ := sign j hj eq E R m he hr hm hy low cap small.1 fail T hs hw
  obtain ⟨proj,_⟩ := plane j hj eq E R m he hr hm hy low cap small.2.1 fail T hs hw
  have steady (y : Species) (hy' : y ∈ T) : velocity j m E R y = 0 := by
    obtain ⟨z,hz,mem,dz⟩ := hs.lift y hy'
    have con := (run j hj eq E R m he hr hm hy low cap small.2.2 T hs hw z mem dz).resolve_right
      (rigid hj he hr hm hs hw (mul_pos pl (hj 7)) proj sgn emb mem dz)
    have e : z = fun _ => z 0 := funext con
    have h := dz 0
    rw [hz] at h
    exact h.unique (by rw [e]; exact hasDerivAt_const _ _)
  exact fun u hu v hv => stationary_unique hj he hr hm hs hw hu hv (steady u hu) (steady v hv)

#print axioms slow_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
