import VariationUniform
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

def response (u : ℝ × Space) : Species := (q.flow u.1 u.2).2

def step (x : Species) (w : Space) : Species :=
  fderiv ℝ q.response (1,m,x) (w.1,0,w.2)

def row (x : Species) (w v : Space) : Space :=
  (∑ j, velocity k m E R x j * w.2 j, v.2 - q.step x w)

def matrix (σ : Equiv.Perm ι) (x : ι → Species) : (ι → Space) →L[ℝ] (ι → Space) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w i => q.row (x i) (w i) (w (σ i))
    map_add' := by
      intro w v
      funext i
      apply Prod.ext
      · simp [row,mul_add,Finset.sum_add_distrib]
      · have a : ((w i).1+(v i).1, (0:ℝ), (w i).2+(v i).2) =
            ((w i).1,(0:ℝ),(w i).2) + ((v i).1,0,(v i).2) := by simp [Prod.mk_add_mk]
        simp only [Pi.add_apply,row,Prod.fst_add,Prod.snd_add,step,a,map_add]
        abel
    map_smul' := by
      intro c w
      funext i
      apply Prod.ext
      · simp [row,Finset.mul_sum,mul_left_comm]
      · have a : (c • (w i).1,(0:ℝ),c • (w i).2) =
            c • ((w i).1,(0:ℝ),(w i).2) := by simp [Prod.smul_mk]
        change c • (w (σ i)).2 - fderiv ℝ q.response (1,m,x i)
          (c • (w i).1,0,c • (w i).2) = c • ((w (σ i)).2 - q.step (x i) (w i))
        rw [a,map_smul,smul_sub]
        rfl
  }

theorem approx_row {x y : Species} {n r : ℝ} {c : ℝ≥0}
    (a : ApproximatesLinearOn q.response (fderiv ℝ q.response (1,m,x))
      (closedBall (1,m,x) r) c) (hn : dist n m ≤ r)
    {u v : Space} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (s t : Space) :
    ‖q.join n x y u s - q.join n x y v t - q.row x (u-v) (s-t)‖ ≤ c * ‖u-v‖ := by
  let P := fun w : Space => ((1:ℝ)+w.1,n,x+w.2)
  have mem (w : Space) (hw : ‖w‖ ≤ r) : P w ∈ closedBall (1,m,x) r := by
    simp only [P,mem_closedBall,Prod.dist_eq,max_le_iff,dist_self_add_left]
    exact ⟨(norm_fst_le w).trans hw,hn,(norm_snd_le w).trans hw⟩
  have d : P u - P v = ((u-v).1,(0:ℝ),(u-v).2) := by
    simp [P,Prod.mk_sub_mk]
  have b := a _ (mem u hu) _ (mem v hv)
  rw [d] at b
  have eq : q.join n x y u s - q.join n x y v t - q.row x (u-v) (s-t) =
      (0,-(q.response (P u) - q.response (P v) - q.step x (u-v))) := by
    apply Prod.ext
    · simp [join,row,mul_sub,Finset.sum_sub_distrib]
    · simp only [join,row,Prod.snd_sub]
      change y+s.2-q.advance n u x-(y+t.2-q.advance n v x)-(s.2-t.2-q.step x (u-v)) =
        -(q.advance n u x-q.advance n v x-q.step x (u-v))
      abel
  rw [eq,Prod.norm_def,norm_neg]
  simpa [Prod.norm_def,step] using b

theorem uniform_matrix (h : IsCompact S) {c : ℝ≥0} (hc : 0 < c) :
    ∃ r > (0:ℝ), ∀ n, dist n m ≤ r → ∀ (ι : Type) [Fintype ι] (σ : Equiv.Perm ι)
      (x : ι → Species), (∀ i, x i ∈ S) →
      ApproximatesLinearOn (q.residual n σ x) (q.matrix σ x) (closedBall 0 r) c := by
  have sm : ContDiff ℝ 2 q.response := q.regular.snd
  obtain ⟨r,hr,a⟩ := compact_approx sm
    (h.image (show Continuous (fun x : Species => ((1:ℝ),m,x)) by fun_prop)) hc
  refine ⟨r,hr,?_⟩
  intro n hn I inst σ x hx u hu v hv
  rw [mem_closedBall,dist_zero_right] at hu hv
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (q.approx_row (y := x (σ i)) (a _ ⟨x i,hx i,rfl⟩) hn
    ((norm_le_pi_norm u i).trans hu) ((norm_le_pi_norm v i).trans hv)
    (u (σ i)) (v (σ i))).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) i) c.coe_nonneg)

#print axioms uniform_matrix

end Model
end
end GlobalEnvZ.Variation
