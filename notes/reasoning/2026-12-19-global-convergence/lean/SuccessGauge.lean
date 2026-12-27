import SuccessBody

namespace GlobalEnvZ.Success.Shape
open GlobalEnvZ.Nine Set
open scoped Pointwise
noncomputable section

variable (p : Shape)

theorem symm_mem {x : X} (hx : x ∈ p.ball) : -x ∈ p.ball := by
  suffices p.ball ⊆ (fun y => -y) ⁻¹' p.ball from this hx
  apply closedConvexHull_min
  · intro y hy
    rcases hy with h|h
    · exact p.opp h
    · exact p.atom h
  · intro y hy z hz a b ha hb hs
    change -(a • y + b • z) ∈ p.ball
    rw [neg_add,← smul_neg,← smul_neg]
    exact p.cv hy hz ha hb hs
  · exact p.closed.preimage continuous_neg

theorem extend (f : X →L[ℝ] X) (hf : ∀ x ∈ p.atoms, f x ∈ p.ball) :
    ∀ x ∈ p.ball, f x ∈ p.ball := by
  suffices p.ball ⊆ f ⁻¹' p.ball from fun _ hx => this hx
  apply closedConvexHull_min
  · intro x hx
    rcases hx with h|h
    · exact hf x h
    · have he := p.symm_mem (hf (-x) h)
      rw [map_neg,neg_neg] at he
      exact he
  · intro x hx y hy a b ha hb hs
    change f _ ∈ p.ball
    rw [map_add,map_smul,map_smul]
    exact p.cv hx hy ha hb hs
  · exact p.closed.preimage f.continuous

def costOf := gauge p.ball

theorem member {x : X} (h : p.costOf x ≤ 1) : x ∈ p.ball := by
  have he := (gauge_le_one_iff_mem_closure p.cv p.neighborhood).mp h
  rwa [p.closed.closure_eq] at he

theorem add (x y : X) : p.costOf (x+y) ≤ p.costOf x + p.costOf y :=
  gauge_add_le p.cv p.body.absorbs x y

theorem neg (x : X) : p.costOf (-x) = p.costOf x :=
  gauge_neg (fun _ => p.symm_mem) x

theorem scale (x : X) (r : ℝ) : p.costOf (r • x) = |r| * p.costOf x := by
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
    exact gauge_smul_of_nonneg hr x
  · rw [abs_of_nonpos hr,← p.neg (r • x),← neg_smul]
    exact gauge_smul_of_nonneg (neg_nonneg.mpr hr) x

theorem base_cost {x : X} (h : p.base x) : p.costOf x ≤ p.W x := by
  have hn : 0 ≤ p.W x := le_trans (by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg h.a0 h.z0)
      (mul_nonneg p.tp.le h.t0)) h.h0) h.w0) (p.lower h)
  by_contra! hgt
  obtain ⟨r,hr,hr'⟩ := exists_between hgt

  have hp := hn.trans_lt hr
  let u := r⁻¹
  have hu : 0 ≤ u := (inv_pos.mpr hp).le
  have hx : u • x ∈ p.atoms := by
    left
    constructor
    · unfold base
      simp only [Pi.smul_apply,smul_eq_mul]
      refine ⟨mul_nonneg hu h.a0,?_,?_,mul_nonneg hu h.h0,mul_nonneg hu h.w0,?_,
        mul_le_mul_of_nonneg_left h.upper hu⟩
      · linarith only [mul_nonneg hu h.z0]
      · linarith only [mul_nonneg hu h.t0]
      · linarith only [mul_nonneg hu h.lower]
    · rw [show p.W (u • x) = u*p.W x by simp [W,Nine.Shape.W]; ring]
      exact (inv_mul_le_iff₀ hp).mpr (by simpa using hr.le)
  have hl : p.costOf (u • x) ≤ 1 := gauge_le_one_of_mem (p.atom hx)
  rw [p.scale,abs_of_nonneg hu] at hl
  have hl' : p.costOf x ≤ r := by simpa using (inv_mul_le_iff₀ hp).mp hl
  exact hr'.not_ge hl'


theorem extra_cost {x : X} (hx : p.Extra x) : p.costOf x ≤ p.ρ := by
  have hr : 0 < p.ρ := zero_lt_one.trans_le p.rho
  have he : p.ρ⁻¹ • x ∈ p.atoms := Or.inr (Or.inr (Or.inr ⟨x,hx,rfl⟩))
  have hc : p.costOf (p.ρ⁻¹ • x) ≤ 1 := gauge_le_one_of_mem (p.atom he)
  rw [p.scale,abs_of_pos (inv_pos.mpr hr)] at hc
  simpa using (inv_mul_le_iff₀ hr).mp hc

theorem pure_cost : p.costOf pureC ≤ 1 :=
  gauge_le_one_of_mem (p.atom (Or.inr (Or.inr (Or.inl rfl))))

end
end GlobalEnvZ.Success.Shape
