import VariationLimit
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

abbrev Node := Species × Space

def defect (u v : Node) : ℝ :=
  max ‖q.join m u.1 v.1 0 0‖ ‖q.row u.1 u.2 v.2‖

private theorem aux (m : ℝ) (a v : Species → Species)
    (D : ℝ × Space → (ℝ × Space →L[ℝ] Species))
    (ca : Continuous a) (cv : Continuous v) (cd : Continuous D) :
    Continuous (fun p : Node × Node =>
      max ‖((∑ j, v p.1.1 j * (0:Space).2 j),p.2.1+(0:Space).2-a p.1.1)‖
        ‖((∑ j, v p.1.1 j * p.1.2.2 j),p.2.2.2 - D (1,m,p.1.1) (p.1.2.1,0,p.1.2.2))‖) := by
  fun_prop

theorem defect_continuous : Continuous (Function.uncurry q.defect) := by
  have sm : ContDiff ℝ 2 q.response := q.regular.snd
  have cf := sm.continuous
  have df := sm.continuous_fderiv (by norm_num)
  have cv : Continuous (velocity k m E R) :=
    (smooth k E R).continuous.snd.comp (f := fun x : Species => (m,x)) (continuous_const.prodMk continuous_id)
  have adv : Continuous (q.advance m 0) :=
    cf.comp (f := fun x : Species => ((1:ℝ)+(0:Space).1,m,x+(0:Space).2)) (continuous_const.prodMk (continuous_const.prodMk (continuous_id.add continuous_const)))
  exact aux m (q.advance m 0) (velocity k m E R) (fderiv ℝ q.response) adv cv df

theorem chain_approx (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) (b : ℝ) (hb : 0 < b) :
    ∃ z : ℤ → Node, ‖(z 0).2‖ = 1 ∧ ∀ i, z i ∈ S ×ˢ closedBall (0:Space) 1 ∧
      q.defect (z i) (z (i+1)) ≤ b := by
  obtain ⟨N,_,x,v,hx,small,one,tiny⟩ := q.nearly_singular hk hm he hr h no stable hb 0
  let σ := finRotate (N+1)
  obtain ⟨j,_,maxj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have bd (i) := (norm_le_pi_norm v i).trans one.le
  let l := fun i : ℤ => (σ ^ i) j
  refine ⟨fun i => (x (l i),v (l i)),?_,?_⟩
  · change ‖v ((σ ^ (0:ℤ)) j)‖ = 1
    rw [zpow_zero,Equiv.Perm.one_apply]
    exact le_antisymm (bd j) (one.ge.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => maxj i (Finset.mem_univ _))))
  intro i
  refine ⟨⟨hx _,mem_closedBall.mpr (by rw [dist_zero_right]; exact bd _)⟩,?_⟩
  have eq : l (i+1) = σ (l i) := by
    unfold l
    rw [add_comm i,zpow_add,zpow_one,Equiv.Perm.mul_apply]
  dsimp only
  rw [eq]
  exact max_le ((norm_le_pi_norm _ (l i)).trans small.le)
    ((norm_le_pi_norm _ (l i)).trans tiny.le)

/-- The normal variational recurrence has a bounded entire solution.
The normalization includes the change in flight time. -/
theorem bounded_chain (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ (x : ℤ → Species) (v : ℤ → Space), ‖v 0‖ = 1 ∧ ∀ i,
      x i ∈ S ∧ ‖v i‖ ≤ 1 ∧ x (i+1) = (q.flow 1 (m,x i)).2 ∧
      (∑ j, velocity k m E R (x i) j * (v i).2 j) = 0 ∧
      (v (i+1)).2 = q.step (x i) (v i) := by
  obtain ⟨z,one,all⟩ := exact_chain
    (h.1.compact.prod (isCompact_closedBall (0:Space) 1))
    continuous_snd.norm q.defect_continuous (q.chain_approx hk hm he hr h no stable)
  refine ⟨fun i => (z i).1, fun i => (z i).2, one, ?_⟩
  intro i
  obtain ⟨⟨mem,bd⟩,small⟩ := all i
  obtain ⟨a,b⟩ := max_le_iff.mp small
  have e := congrArg Prod.snd (norm_le_zero_iff.mp a)
  have r := norm_le_zero_iff.mp b
  refine ⟨mem,by simpa using bd,?_,congrArg Prod.fst r,sub_eq_zero.mp (congrArg Prod.snd r)⟩
  simpa only [join,advance,Prod.snd_zero,Prod.fst_zero,add_zero,sub_eq_zero] using e

#print axioms bounded_chain

end Model
end
end GlobalEnvZ.Variation
