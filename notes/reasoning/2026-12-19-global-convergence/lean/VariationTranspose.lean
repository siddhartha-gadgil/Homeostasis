import VariationDual
import VariationNormal
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

abbrev Dual := Covector Space

def nextBlock : Space →L[ℝ] Space :=
  (0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Species)

def mainBlock (x : Species) : Space →L[ℝ] Space :=
  (ContinuousLinearMap.proj ()).comp
    ((q.matrix (Equiv.refl Unit) (fun _ => x)).comp
      (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ Space))) - nextBlock

theorem row_eq (x : Species) (w v : Space) :
    q.row x w v = q.mainBlock x w + nextBlock v := by
  change q.row x w v = q.row x w w - ((0:ℝ),w.2) + ((0:ℝ),v.2)
  simp [row,Prod.mk_add_mk,Prod.mk_sub_mk]
  abel

def transpose (σ : Equiv.Perm ι) (x : ι → Species) : (ι → Dual) →ₗ[ℝ] (ι → Dual) where
  toFun z i := (z i).comp (q.mainBlock (x i)) + (z (σ.symm i)).comp nextBlock
  map_add' := by
    intro z w
    funext i
    apply ContinuousLinearMap.ext
    intro v
    simp
    abel
  map_smul' := by
    intro c z
    funext i
    apply ContinuousLinearMap.ext
    intro v
    simp

theorem pairing (σ : Equiv.Perm ι) (x : ι → Species) (z : ι → Dual) (v : ι → Space) :
    ∑ i, q.transpose σ x z i (v i) = ∑ i, z i (q.matrix σ x v i) := by
  change ∑ i, ((z i).comp (q.mainBlock (x i)) + (z (σ.symm i)).comp nextBlock) (v i) =
    ∑ i, z i (q.row (x i) (v i) (v (σ i)))
  simp [row_eq,Finset.sum_add_distrib]
  simpa using (Equiv.sum_comp σ (fun i => z (σ.symm i) (nextBlock (v i)))).symm

theorem band (σ : Equiv.Perm ι) (x : ι → Species) (w : ι → ℝ) (v : ι → Space) (i : ι) :
    ‖q.matrix σ x (fun j => w j • v j) i - w i • q.matrix σ x v i‖ ≤
      |w (σ i)-w i| * ‖v (σ i)‖ := by
  change ‖q.row (x i) (w i • v i) (w (σ i) • v (σ i)) -
    w i • q.row (x i) (v i) (v (σ i))‖ ≤ _
  rw [row_eq,row_eq,map_smul,map_smul,smul_add,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change ‖((0:ℝ),(v (σ i)).2)‖ ≤ _
  simp [Prod.norm_def]

theorem near_dual (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) {b : ℝ} (hb : 0 < b) (L : ℕ) :
    ∃ N ≥ L, ∃ (x : Fin (N+1) → Species) (z : Fin (N+1) → Dual),
      (∀ i, x i ∈ S) ∧ ‖q.residual m (finRotate (N+1)) x 0‖ < b ∧
      ‖z‖ = 1 ∧ ‖q.transpose (finRotate (N+1)) x z‖ < b := by
  let r := (1+b/2)⁻¹
  have rp : 0 < r := by unfold r; positivity
  have rl : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have near : r⁻¹ - 1 = b/2 := by unfold r; rw [inv_inv]; ring
  have pos : 0 < 1-r := by linarith
  obtain ⟨N,hn,x,v,hx,sm,one,tiny⟩ := q.nearly_singular hk hm he hr h no stable
    (show 0 < min b ((1-r)*(b/4)) by positivity) L
  let σ := finRotate (N+1)
  obtain ⟨u,us⟩ := sum_small σ (q.matrix σ x) (q.band σ x) hb rp rl near one
    (lt_min_iff.mp tiny).2
  obtain ⟨z,nz,err⟩ := dual_small (q.matrix σ x) (q.transpose σ x) (q.pairing σ x) hb u us
  exact ⟨N,hn,x,z,hx,(lt_min_iff.mp sm).1,nz,err⟩

#print axioms near_dual

end Model
end
end GlobalEnvZ.Variation
