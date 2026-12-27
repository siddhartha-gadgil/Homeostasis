import VariationGain
open Set
namespace GlobalEnvZ.Variation
variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem one_sided (σ : Equiv.Perm ι) (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) {r : ℝ} (hr : 0 < r) (lt : r < 1) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i, w i = d i + r*w (σ i) := by
  let A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x i => x i - r*x (σ i)
      map_add' := by intro x y; ext i; simp; ring
      map_smul' := by intro c x; ext i; simp; ring }
  have onto : Function.Surjective A := by
    rw [← LinearMap.injective_iff_surjective,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨i,_,maxi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
    have eq : x i = r*x (σ i) := sub_eq_zero.mp (congrFun hx i)
    have e := congrArg abs eq
    rw [abs_mul,abs_of_pos hr] at e
    have z : |x i| ≤ 0 := by nlinarith [maxi (σ i) (Finset.mem_univ _)]
    ext j
    exact abs_nonpos_iff.mp ((maxi j (Finset.mem_univ _)).trans z)
  obtain ⟨w,hw⟩ := onto d
  have recu (i) : w i = d i + r*w (σ i) := sub_eq_iff_eq_add.mp (congrFun hw i)
  refine ⟨w,?_,recu⟩
  obtain ⟨j,_,minj⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have : 0 ≤ w j := by nlinarith [hd j,recu j,minj (σ j) (Finset.mem_univ _)]
  exact fun i => this.trans (minj i (Finset.mem_univ _))

/-- Two geometric sums centred at j, counting the centre once. -/
theorem weights (σ : Equiv.Perm ι) (j : ι) {r : ℝ} (hr : 0 < r) (lt : r < 1) :
    ∃ w : ι → ℝ, 1 ≤ w j ∧ (1-r)*(∑ i, w i) ≤ 2 ∧
      ∀ i, 0 ≤ w i ∧ |w (σ i)-w i| ≤ (r⁻¹-1)*w (σ i) := by
  classical
  let d := fun i => if i = j then (1:ℝ) else 0
  have hd (i) : 0 ≤ d i := by unfold d; split <;> norm_num
  obtain ⟨u,hu,eu⟩ := one_sided σ d hd hr lt
  obtain ⟨v,hv,ev⟩ := one_sided σ.symm d hd hr lt
  have total (z : ι → ℝ) (p : Equiv.Perm ι) (e : ∀ i, z i = d i+r*z (p i)) :
      (1-r)*(∑ i, z i) = 1 := by
    have a := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp p z,show ∑ i, d i = 1 by simp [d]] at a
    linarith
  let w := fun i => u i+v i-d i
  have uw (i) : w i = u i + r*v (σ.symm i) := by unfold w; linarith [ev i]
  have vw (i) : w i = v i + r*u (σ i) := by unfold w; linarith [eu i]
  have pos (i) : 0 ≤ w i := by rw [uw]; exact add_nonneg (hu _) (mul_nonneg hr.le (hv _))
  refine ⟨w,?_,?_,fun i => ⟨pos i,abs_le.mpr ?_⟩⟩
  · rw [uw,eu j,show d j = 1 by simp [d]]
    linarith [mul_nonneg hr.le (hu (σ j)),mul_nonneg hr.le (hv (σ.symm j))]
  · unfold w
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,show ∑ i, d i = 1 by simp [d]]
    linarith [total u σ eu,total v σ.symm ev]
  have a : r*w i ≤ w (σ i) := by
    rw [uw (σ i),σ.symm_apply_apply,vw i]
    nlinarith [mul_nonneg (show 0 ≤ 1-r*r by nlinarith) (hu (σ i))]
  have b : r*w (σ i) ≤ w i := by
    rw [uw (σ i),σ.symm_apply_apply,vw i]
    nlinarith [mul_nonneg (show 0 ≤ 1-r*r by nlinarith) (hv i)]
  have c : w i ≤ r⁻¹*w (σ i) := (le_inv_mul_iff₀ hr).mpr a
  have e : 2-r ≤ r⁻¹ := by rw [inv_eq_one_div,le_div_iff₀ hr]; nlinarith [sq_nonneg (1-r)]
  constructor <;> linarith [mul_le_mul_of_nonneg_right e (pos (σ i))]

#print axioms weights

end GlobalEnvZ.Variation
