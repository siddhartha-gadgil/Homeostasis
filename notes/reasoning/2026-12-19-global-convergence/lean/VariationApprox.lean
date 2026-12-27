import VariationCycle
import Mathlib.Logic.Equiv.Fin.Rotate
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

namespace Model
variable (q : Model k E R (region m E R))

theorem small {z : ℝ → Species} (hz : ∀ t, (m,z t) ∈ region m E R)
    (dz : ∀ t, HasDerivAt z (velocity k m E R (z t)) t) (N : ℕ) :
    ‖q.residual m (finRotate (N+1)) (fun i => z i.val) 0‖ ≤ dist (z (N+1)) (z 0) := by
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr
  intro i
  have orb : q.flow 1 (m,z i.val) = (m,z (i.val+1)) := by
    have e := q.orbit (z := fun t => z (t+i.val)) (fun _ => hz _) (by
      intro t
      simpa [Function.comp_def] using (dz (t+i.val)).scomp t ((hasDerivAt_id' t).add_const (i.val:ℝ))) 1
    simpa [add_comm] using e
  simp only [residual,join,advance,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,
    add_zero,orb,mul_zero,Finset.sum_const_zero,Prod.norm_def,norm_zero]
  by_cases e : i = Fin.last N
  · subst i
    simp [dist_eq_norm,norm_sub_rev]
  rw [coe_finRotate_of_ne_last e]
  simp

theorem approximate (hm : 0 < m) (h : invariant k m E R S) :
    ∃ x₀ ∈ S, ∀ ε > (0:ℝ), ∀ L : ℕ, ∃ N ≥ L, ∃ x : Fin (N+1) → Species,
      x 0 = x₀ ∧ (∀ i, x i ∈ S) ∧ ‖q.residual m (finRotate (N+1)) x 0‖ < ε := by
  obtain ⟨z,mz,dz,rec⟩ := sampled_recurrence h (d := 1) zero_le_one
  have mem (t) : (m,z t) ∈ region m E R := by
    have b := species_bound E R _ (h.1.totals _ (mz t)) (h.1.nonneg _ (mz t))
    exact ⟨⟨hm.le,(lt_add_one _).le⟩,b.1,fun i => (b.2 i).trans (by linarith)⟩
  refine ⟨z 0,mz 0,?_⟩
  intro ε he L
  obtain ⟨n,hn,near⟩ := frequently_atTop.mp (rec.frequently (Metric.ball_mem_nhds _ he)) (L+1)
  cases n with
  | zero => omega
  | succ N =>
    refine ⟨N,by omega,fun i => z i.val,by simp,fun i => mz _,(q.small mem dz N).trans_lt ?_⟩
    simpa using near

#print axioms approximate
theorem unstable_closing (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∀ L : ℕ, ∃ N ≥ L, ∃ x : Fin (N+1) → Species,
      (∀ i, x i ∈ S) ∧ ‖q.residual m (finRotate (N+1)) x 0‖ < ε ∧
      ∀ n ∈ Ioo m (m+δ), ∀ w, ‖w‖ < δ → q.residual n (finRotate (N+1)) x w ≠ 0 := by
  obtain ⟨u,hu,near⟩ := q.approximate hm h
  obtain ⟨r,pos,ball⟩ := Metric.mem_nhds_iff.mp
    ((open_initial k m E R).mem_nhds (in_initial hk hm he hr h.1 no u hu))
  refine ⟨min r 1,lt_min pos one_pos,?_⟩
  intro ε hp L
  obtain ⟨N,hn,x,hx,mem,small⟩ := near ε hp L
  refine ⟨N,hn,x,mem,small,?_⟩
  intro n hN w hw
  have norm (j) : ‖w j‖ < min r 1 := (norm_le_pi_norm w j).trans_lt hw
  apply q.no_root hk he hr (stable n hN.1) _ _ _ 0
  · apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,hx]
    change dist n m < r ∧ dist (u+(w 0).2) u < r
    rw [dist_eq_norm (u+_),add_sub_cancel_left]
    constructor
    · rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hN.1,hN.2,min_le_left r 1]
    exact ((norm_snd_le (w 0)).trans_lt (norm 0)).trans_le (min_le_left _ _)
  intro j
  have lt := ((norm_fst_le (w j)).trans_lt (norm j)).trans_le (min_le_right _ _)
  rw [Real.norm_eq_abs,abs_lt] at lt
  linarith

#print axioms unstable_closing

end Model
end
end GlobalEnvZ.Variation
