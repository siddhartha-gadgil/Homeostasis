import NetSlowCoreBoundaryAlign
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem stock_stationary (hk : ∀ i, 0 < k i) (hS : Critical.Core k m E R S)
    (z : Species) (hz : z ∈ S) (hext : IsMinOn (Critical.W k) S z ∨ IsMaxOn (Critical.W k) S z) :
    k 8 * β k * z 0 * (z 6 - Growth.Y k) + m * (E + R - Critical.W k z) = 0 := by
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have der := W_deriv (k := k) g _ 0 (hasDerivAt_pi.mp (dg 0))
  rw [hg,drift hk] at der
  rcases hext with h | h
  · have hh : IsLocalMin (fun t => Critical.W k (g t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg]
      exact h (hcl t)
    exact hh.hasDerivAt_eq_zero der
  · have hh : IsLocalMax (fun t => Critical.W k (g t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg]
      exact h (hcl t)
    exact hh.hasDerivAt_eq_zero der

theorem ordered_core (hk : ∀ i, 0 < k i) (hE : 0 < E) (hm : 0 ≤ m)
    (hS : Critical.Core k m E R S)
    (hclosed : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hn : ∀ z ∈ S, Critical.W k z < E + R)
    (ho : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Critical.W k y ≤ Critical.W k x → y 0 < x 0 ∧ x 6 < y 6) :
    S.Subsingleton := by
  intro u hu v hv
  obtain ⟨x,hx,hmax⟩ := hS.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_W k).continuousOn
  obtain ⟨y,hy,hmin⟩ := hS.compact.exists_isMinOn ⟨u,hu⟩ (continuous_W k).continuousOn
  have ex := stock_stationary hk hS x hx (Or.inr hmax)
  have ey := stock_stationary hk hS y hy (Or.inl hmin)
  have hd := (coeff hk).2.2.2
  have hp : 0 < y 0 := by
    rcases hm.eq_or_lt with e|e
    · subst m
      exact Critical.Core.adp hk hE hS y hy (hclosed rfl y hy)
    by_contra! h
    rw [le_antisymm h (hS.nonneg y hy 0),mul_zero,zero_mul,zero_add] at ey
    exact (mul_pos e (show 0 < E + R - Critical.W k y by linarith [hn y hy])).ne' ey
  have hs : y 6 ≤ Growth.Y k := by
    by_contra! h
    exact (add_pos_of_pos_of_nonneg (mul_pos (mul_pos hd hp) (sub_pos.mpr h))
      (mul_nonneg hm (by linarith [hn y hy] : 0 ≤ E + R - Critical.W k y))).ne' ey
  have hxy : x = y := by
    by_contra h
    obtain ⟨h₀,h₆⟩ := ho x hx y hy h (hmin hx)
    linarith only [ex,ey,mul_lt_mul_of_pos_left h₆ (mul_pos hd (hp.trans h₀)),
      mul_le_mul_of_nonneg_right h₀.le (mul_nonneg hd.le (sub_nonneg.mpr hs)),
      mul_le_mul_of_nonneg_left (show Critical.W k y ≤ Critical.W k x from hmin hx) hm]
  subst x
  by_contra h
  exact (ho u hu v hv h (le_trans (hmax hv) (hmin hu))).1.not_ge
    (ho v hv u hu (Ne.symm h) (le_trans (hmax hu) (hmin hv))).1.le


#print axioms ordered_core
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
