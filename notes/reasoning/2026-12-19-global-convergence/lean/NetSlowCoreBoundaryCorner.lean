import NetSlowCoreBoundaryIsolate
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem corner_only (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : R ≤ Growth.Y k)
    (h : Critical.Core k 0 E R S) (x : Species) (hx : x ∈ S) : x = corner E R := by
  obtain ⟨y,hy',my⟩ := h.compact.exists_isMaxOn ⟨x,hx⟩ (continuous_W k).continuousOn
  apply W_zero hk _ (h.nonneg x hx) (h.totals x hx)
  refine le_antisymm ((show Critical.W k x ≤ Critical.W k y from my hx).trans ?_)
    (Critical.lower hk _ (h.nonneg x hx)).1
  by_contra! pos
  have a := Critical.Core.adp hk he h y hy' pos
  have d := stock_stationary hk h y hy' (.inr my)
  rw [zero_mul,add_zero] at d
  have e := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left
    (mul_pos (Critical.coeff hk).2.2.2 a).ne')
  have n := h.nonneg y hy'
  have t : y 4 + y 5 + y 6 + y 7 = R := congrFun (h.totals y hy') 1
  have z : y 7 = 0 := by linarith only [hy,e,t,n 4,n 5,n 7]
  obtain ⟨g,hg,mem,dg⟩ := h.lift y hy'
  have mn : IsLocalMin (fun u => g u 7) 0 := by
    apply Eventually.of_forall
    intro u
    dsimp
    rw [hg,z]
    exact h.nonneg _ (mem u) 7
  have f := mn.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dg 0) 7)
  rw [hg] at f
  have b : 0 < y 6 := hr.trans_le (hy.trans_eq e.symm)
  simp [velocity,envz_field,z,(hk 8).ne',a.ne',b.ne'] at f

#print axioms corner_only
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
