import ResidenceExchangeSimple
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

/-- An absolute phosphorylated pool suffices even below 20 percent.
The rate allowance grows with the smaller of two measured pools. -/
theorem exchange_pool (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {P Z : ℝ} (hp : x 6+x 7 = P) (ab : 35*E ≤ R)
    (hz : Z = 2 ∨ Z = 2.4) (lo : 7*Z*E ≤ 2*P) (hi : P ≤ 0.30*R)
    (ha : Sensor.ratio k*E ≤ min (Z*R/35) (2*P/7))
    (hb : (Sensor.ratio k+productive k/(k 9+k 10))*E ≤ 2*min (Z*R/35) (2*P/7)) :
    Cut.ClassGlobal k m E R := by
  let W := min (Z*R/35) (2*P/7)
  have hZ : 0 < Z := by rcases hz with rfl|rfl <;> norm_num
  have hw : Z*E ≤ W := le_min (by linarith only [mul_le_mul_of_nonneg_left ab hZ.le])
    (by linarith only [lo])
  have pos := (mul_pos hZ he).trans_le hw
  let S := W/Z
  have eq : Z*S = W := mul_div_cancel₀ _ hZ.ne'
  have hs : E ≤ S := (mul_le_mul_iff_right₀ hZ).mp (eq.symm ▸ hw)
  have y : W ≤ Z*R/35 := min_le_left _ _
  have u : W ≤ 2*P/7 := min_le_right _ _
  have hr : 35*S ≤ R := (mul_le_mul_iff_right₀ hZ).mp (by linarith only [eq,y])
  have hh : P ≤ 10.5*S := by
    have lw : Z*P ≤ 10.5*W := by
      unfold W
      rcases min_choice (Z*R/35) (2*P/7) with h|h <;> rw [h] <;> rcases hz with rfl|rfl <;> linarith only [hi,lo,he]
    exact (mul_le_mul_iff_right₀ hZ).mp (by linarith only [eq,lw])
  let g := W/(2*E)
  have s : 2*g*E = W := by unfold g; field_simp
  refine exchange_scale hk hm he hx tx hs hr ?_ (hp.symm ▸ hh)
    (show 0 ≤ g by unfold g; positivity) (s.trans eq.symm) (exchange_simple hk ?_ ?_)
  · rcases hz with rfl|rfl
    · exact Or.inl ⟨rfl, by linarith only [eq,u,hp]⟩
    exact Or.inr ⟨rfl, by linarith only [eq,u,hp]⟩
  · exact (mul_le_mul_iff_left₀ he).mp (ha.trans_eq s.symm)
  · exact (mul_le_mul_iff_left₀ he).mp (hb.trans_eq (by change 2*W = _; linarith only [s]))

#print axioms exchange_pool
end
end GlobalEnvZ.Residence
