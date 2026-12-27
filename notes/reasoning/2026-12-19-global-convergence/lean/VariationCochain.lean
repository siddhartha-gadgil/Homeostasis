import VariationTranspose
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem block_apply (x : Species) (w : Space) :
    q.mainBlock x w = q.row x w 0 := by rw [q.row_eq,map_zero,add_zero]

private theorem block_aux (m : ℝ) (v : Species → Species)
    (D : ℝ × Space → (ℝ × Space →L[ℝ] Species))
    (cv : Continuous v) (cd : Continuous D) (w : Space) :
    Continuous (fun x => ((∑ j, v x j * w.2 j), (0:Species) - D (1,m,x) (w.1,0,w.2))) := by
  fun_prop

theorem block_cont : Continuous q.mainBlock := by
  rw [← continuousOn_univ,continuousOn_clm_apply]
  intro w
  simp only [block_apply]
  have sm : ContDiff ℝ 2 q.response := q.regular.snd
  have cv : Continuous (velocity k m E R) :=
    (smooth k E R).continuous.snd.comp (f := fun x : Species => (m,x)) (continuous_const.prodMk continuous_id)
  exact (block_aux m _ _ cv (sm.continuous_fderiv (by norm_num)) w).continuousOn

abbrev CoNode := Species × Dual

def codefect (u v : CoNode) : ℝ :=
  max ‖q.join m u.1 v.1 0 0‖ ‖v.2.comp (q.mainBlock u.1) + u.2.comp nextBlock‖

theorem codefect_cont : Continuous (Function.uncurry q.codefect) := by
  have adv : Continuous (q.advance m 0) :=
    (show ContDiff ℝ 2 q.response from q.regular.snd).continuous.comp
      (f := fun x : Species => ((1:ℝ)+(0:Space).1,m,x+(0:Space).2))
      (continuous_const.prodMk (continuous_const.prodMk (continuous_id.add continuous_const)))
  have block := q.block_cont
  change Continuous (fun p : CoNode × CoNode => q.codefect p.1 p.2)
  simp only [codefect,join,Prod.snd_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  fun_prop

theorem cochain (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ (x : ℤ → Species) (z : ℤ → Dual), ‖z 0‖ = 1 ∧ ∀ i,
      x i ∈ S ∧ ‖z i‖ ≤ 1 ∧ x (i+1) = (q.flow 1 (m,x i)).2 ∧
      ∀ w, z (i+1) (q.row (x i) w 0) + z i (nextBlock w) = 0 := by
  have ap (b : ℝ) (hb : 0 < b) :
      ∃ z : ℤ → CoNode, ‖(z 0).2‖ = 1 ∧ ∀ i, z i ∈ S ×ˢ closedBall (0:Dual) 1 ∧
        q.codefect (z i) (z (i+1)) ≤ b := by
    obtain ⟨N,_,x,v,hx,small,one,tiny⟩ := q.near_dual hk hm he hr h no stable hb 0
    let σ := finRotate (N+1)
    obtain ⟨j,_,maxj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
    have bd (i) := (norm_le_pi_norm v i).trans one.le
    let l := fun i : ℤ => (σ ^ i) (σ j)
    refine ⟨fun i => (x (l i),v (σ.symm (l i))),?_,?_⟩
    · change ‖v (σ.symm ((σ ^ (0:ℤ)) (σ j)))‖ = 1
      rw [zpow_zero,Equiv.Perm.one_apply,σ.symm_apply_apply]
      exact le_antisymm (bd j) (one.ge.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        (fun i => maxj i (Finset.mem_univ _))))
    intro i
    refine ⟨⟨hx _,mem_closedBall.mpr (by rw [dist_zero_right]; exact bd _)⟩,?_⟩
    have eq : l (i+1) = σ (l i) := by
      unfold l
      rw [add_comm i,zpow_add,zpow_one,Equiv.Perm.mul_apply]
    dsimp only
    rw [eq,σ.symm_apply_apply]
    exact max_le ((norm_le_pi_norm _ (l i)).trans small.le)
      ((norm_le_pi_norm _ (l i)).trans tiny.le)
  obtain ⟨z,one,all⟩ := exact_chain
    (h.1.compact.prod (isCompact_closedBall (0:Dual) 1))
    continuous_snd.norm q.codefect_cont ap
  refine ⟨fun i => (z i).1,fun i => (z i).2,one,?_⟩
  intro i
  obtain ⟨⟨mem,bd⟩,small⟩ := all i
  obtain ⟨a,b⟩ := max_le_iff.mp small
  have e := congrArg Prod.snd (norm_le_zero_iff.mp a)
  refine ⟨mem,by simpa using bd,?_,fun w => ?_⟩
  · simpa only [join,advance,Prod.snd_zero,Prod.fst_zero,add_zero,sub_eq_zero] using e
  rw [← q.block_apply]
  exact DFunLike.congr_fun (norm_le_zero_iff.mp b) w

#print axioms cochain

end Model
end
end GlobalEnvZ.Variation
