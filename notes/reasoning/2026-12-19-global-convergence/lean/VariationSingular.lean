import VariationMatrix
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem nearly_singular (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) {b : ℝ} (hb : 0 < b) (L : ℕ) :
    ∃ N ≥ L, ∃ (x : Fin (N+1) → Species) (v : Fin (N+1) → Space),
      (∀ i, x i ∈ S) ∧ ‖q.residual m (finRotate (N+1)) x 0‖ < b ∧
      ‖v‖ = 1 ∧ ‖q.matrix (finRotate (N+1)) x v‖ < b := by
  obtain ⟨δ,hd,close⟩ := q.unstable_closing hk hm he hr h no stable
  let c : ℝ≥0 := ⟨b/2,by positivity⟩
  obtain ⟨r,hp,ap⟩ := q.uniform_matrix h.1.compact (c := c) (show 0 < b/2 by positivity)
  let s := min r (δ/2)
  have hs : 0 < s := by unfold s; positivity
  have sd : s < δ := (min_le_right _ _).trans_lt (half_lt_self hd)
  obtain ⟨N,hn,x,hx,bound,avoid⟩ := close (min b (b/2*s)) (by positivity) L
  obtain ⟨tiny,small⟩ := lt_min_iff.mp bound
  let σ := finRotate (N+1)
  have cont : Continuous (fun n : ℝ => ‖q.residual n σ x 0‖) :=
    ((q.smooth_residual σ x).continuous.comp (continuous_id.prodMk continuous_const)).norm
  have near : ∀ᶠ n in 𝓝[>] m, ‖q.residual n σ x 0‖ < b/2*s :=
    (cont.continuousAt.eventually (gt_mem_nhds small)).filter_mono nhdsWithin_le_nhds
  have above : ∀ᶠ n in 𝓝[>] m, m < n := self_mem_nhdsWithin
  obtain ⟨n,sm,lo,hi⟩ := (near.and (above.and
    (eventually_lt_nhds (show m < m+s by linarith) |>.filter_mono nhdsWithin_le_nhds))).exists
  change m < n at lo
  have nd : dist n m ≤ r := by
    rw [Real.dist_eq,abs_le]; constructor <;> linarith [show s ≤ r from min_le_left _ _]
  refine ⟨N,hn,x,?_⟩
  obtain ⟨v,norm,err⟩ := small_gain hb hs
    (fun u hu w hw => ap n nd _ σ x hx u (closedBall_subset_closedBall (min_le_left r (δ/2)) hu)
      w (closedBall_subset_closedBall (min_le_left r (δ/2)) hw)) sm.le
    (fun w hw => avoid n ⟨lo,by linarith⟩ w (lt_of_le_of_lt
      (by simpa [mem_closedBall] using hw : ‖w‖ ≤ s) sd))
  exact ⟨v,hx,tiny,norm,err⟩

#print axioms nearly_singular

end Model
end
end GlobalEnvZ.Variation
