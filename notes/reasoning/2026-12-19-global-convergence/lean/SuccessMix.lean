import SuccessLift

namespace GlobalEnvZ.Success.Shape
open GlobalEnvZ.Nine
noncomputable section

variable (p : Shape) {a z t b y r U V c : ℝ}

/-- Pair all positive mass with the same normalized negative simplex.
Any unused negative mass is carried separately. -/
theorem mix (u : Trap p.d U a z t 0) (v : Simplex V b y r)
    (hu : U ≤ V) (hc : 0 ≤ c) (hc' : c ≤ V) :
    p.costOf (vec (a-b) (z-y) (t-r) (-U) V c) ≤ p.ρ*V := by
  obtain ⟨ha,hz,ht,hm,hd,_,hU⟩ := u
  obtain ⟨hb,hy,hr,hv⟩ := v
  obtain ⟨a',z',t',hpos,ea,ez,et⟩ :
      ∃ a' z' t', Trap p.d 1 a' z' t' 0 ∧ U*a'=a ∧ U*z'=z ∧ U*t'=t := by
    rcases hU.eq_or_lt with h|h
    · exact ⟨1,0,0,⟨zero_le_one,le_rfl,le_rfl,by ring,by simpa using p.dp.le,
        le_rfl,zero_le_one⟩,by linarith,by linarith,by linarith⟩
    refine ⟨a/U,z/U,t/U,⟨div_nonneg ha h.le,div_nonneg hz h.le,div_nonneg ht h.le,
      ?_,?_,le_rfl,zero_le_one⟩,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne',
      mul_div_cancel₀ _ h.ne'⟩
    · rw [← add_div,← add_div,hm,div_self h.ne']
    · rw [mul_one,div_le_iff₀ h]; exact hd
  rcases (hc.trans hc').eq_or_lt with h|h
  · have eq : vec (a-b) (z-y) (t-r) (-U) V c = 0 := by
      ext i
      fin_cases i <;> simp [vec] <;> linarith
    rw [eq,← h,mul_zero]
    exact gauge_zero.le
  have lo := div_nonneg hc h.le
  have hi := (div_le_one h).mpr hc'
  have vn : Simplex 1 (b/V) (y/V) (r/V) :=
    ⟨div_nonneg hb h.le,div_nonneg hy h.le,div_nonneg hr h.le,by
      rw [← add_div,← add_div,hv,div_self h.ne']⟩
  have un : Trap p.d 1 a' z' t' (c/V) :=
    ⟨hpos.a0,hpos.z0,hpos.t0,hpos.mass,hpos.upper,lo,hi⟩
  let x := vec (a'-b/V) (z'-y/V) (t'-r/V) (-1) 1 (c/V)
  let w := vec (-(b/V)) (-(y/V)) (-(r/V)) 0 1 (c/V)
  have hx : p.costOf x ≤ p.ρ := p.extra_cost (.pair un vn)
  have hw : p.costOf w ≤ p.ρ := p.extra_cost (.single vn lo hi)
  have eq : vec (a-b) (z-y) (t-r) (-U) V c = U • x + (V-U) • w := by
    ext i
    fin_cases i <;> simp [vec,x,w] <;>
      linarith only [ea,ez,et,mul_div_cancel₀ b h.ne',mul_div_cancel₀ y h.ne',
        mul_div_cancel₀ r h.ne',mul_div_cancel₀ c h.ne']
  rw [eq]
  apply (p.add _ _).trans
  rw [p.scale,p.scale,abs_of_nonneg hU,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hx hU,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hu)]

#print axioms mix
end
end GlobalEnvZ.Success.Shape
