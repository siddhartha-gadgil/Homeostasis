import ResidenceDemand
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem demand_pool (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {g P : ℝ} (hg : 0 ≤ g) (hp : x 6+x 7 = P)
    (pools : (9+8*g)*E ≤ min P (R-P))
    (spare : productive k*E ≤ m*P+g*min (k 1) (k 9+k 10)*E) :
    Cut.ClassGlobal k m E R := by
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have u : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have v := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  let γ := (x 0+x 7)/(x 0+x 7+x 1)
  have pc : 0 < γ := div_pos (add_pos (hx.1 0) (hx.1 7)) v
  have h : γ*productive k ≤ g*min (k 1) (k 9+k 10) := by
    apply (mul_le_mul_iff_left₀ he).mp
    have z := demand_stock hk hm hx tx
    rw [hp] at z
    exact z.trans (by linarith only [spare])
  apply weighted_global hk hm he hx tx hg _ (Or.inr (le_refl γ)) (θ := γ)
  · exact div_le_div_of_nonneg_right (by linarith [hx.1 0]) v.le
  · have b := hk 1
    have d := hk 3
    have f := hk 4
    have eq : Sensor.ratio k*k 1 = productive k := by
      unfold Sensor.ratio productive
      field_simp
    apply (mul_le_mul_iff_left₀ b).mp
    rw [mul_assoc,eq]
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hg)
  · have c := hk 2
    have d := hk 3
    have f := hk 4
    have j := hk 7
    have bound : ceiling (k 2) (k 3) (k 4) (k 7) ≤ productive k := by
      unfold ceiling productive
      field_simp
      linarith only [mul_pos c j,mul_pos c f]
    exact (mul_le_mul_of_nonneg_left bound pc.le).trans (h.trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hg).trans
      (le_add_of_nonneg_right (mul_pos pc (hk 9)).le)))
  obtain ⟨a,b⟩ := le_min_iff.mp pools
  apply le_min <;> linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5,hx.1 7]

#print axioms demand_pool
end
end GlobalEnvZ.Residence
