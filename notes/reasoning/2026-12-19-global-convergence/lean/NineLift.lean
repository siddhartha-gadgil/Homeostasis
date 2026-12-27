import NineGauge
namespace GlobalEnvZ.Nine
noncomputable section

def vec (a z t h w c : ℝ) : X := ![a,z,t,h,w,c]

namespace Shape
variable (p : Shape) {a z t h w c : ℝ}

theorem cost_base (hx : LiftedCone p.b p.l p.g p.s a z t h w c) :
    p.costOf (vec a z t h w c) ≤ (1+p.α)*a+z+p.θ*t+(1+p.α+p.β)*h+w :=
  p.base_cost (x := vec a z t h w c) hx

theorem cost_trap (hx : Trap p.d w a z t c) :
    p.costOf (vec a z t (-w) w c) ≤ w := by
  obtain ⟨ha,hz,ht,hm,hu,hc,hc'⟩ := hx
  rcases (hc.trans hc').eq_or_lt with hw|hw
  · have ht' : t = 0 := by linarith
    have hz' : z = 0 := by linarith
    have ha' : a = 0 := by linarith
    have hc'' : c = 0 := by linarith
    rw [← hw,ht',hz',ha',hc'',neg_zero,show vec 0 0 0 0 0 0 = 0 by
      ext i; fin_cases i <;> simp [vec]]
    exact gauge_zero.le
  have hv : vec (a/w) (z/w) (t/w) (-1) 1 (c/w) ∈ p.atoms := by
    right
    refine ⟨rfl,rfl,div_nonneg ha hw.le,div_nonneg hz hw.le,div_nonneg ht hw.le,
      ?_,?_,div_nonneg hc hw.le,(div_le_one hw).mpr hc'⟩
    · change a/w+z/w+t/w = 1
      rw [← add_div,← add_div,hm,div_self hw.ne']
    · change t/w ≤ p.d*1
      rw [mul_one,div_le_iff₀ hw]
      exact hu
  have he : vec a z t (-w) w c = w • vec (a/w) (z/w) (t/w) (-1) 1 (c/w) := by
    ext i
    fin_cases i <;> simp [vec,mul_div_cancel₀ _ hw.ne']
  rw [he,p.scale,abs_of_pos hw]
  exact mul_le_of_le_one_right hw.le (gauge_le_one_of_mem (p.atom hv))

theorem bind_output (hx : LiftedCone p.b p.l p.g p.s a z t h w c) :
    p.costOf (vec (a+h+w) z t (-w) w c) ≤
      (1+p.α)*a+z+p.θ*t+(1+p.α+p.β)*h+w := by
  obtain ⟨ha,hz,ht,hh,hw,hl,hu⟩ := hx
  have hg := mul_nonneg p.gp.le hh
  have hs := mul_nonneg p.sp.le hh
  have hlp := zero_le_one.trans p.low
  have hbp := hlp.trans p.high
  have hm := mul_nonneg hbp hg
  have hn := mul_nonneg hlp hs
  have hu₁ := mul_nonneg hbp (add_nonneg (add_nonneg ha hh) hz)
  have hu₂ := mul_nonneg hlp ht
  let x := vec (a+h) (z+p.g*h) (t+p.s*h) 0 0 (min c 0)
  let y := vec 0 (p.g*h) (p.s*h) 0 0 0
  let u := vec w 0 0 (-w) w (max c 0)
  have hx' : LiftedCone p.b p.l p.g p.s (a+h) (z+p.g*h) (t+p.s*h) 0 0 (min c 0) := by
    refine ⟨add_nonneg ha hh,by simpa,by simpa,le_rfl,le_rfl,?_,min_le_right _ _⟩
    rcases le_total c 0 with h'|h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith
  have hy : LiftedCone p.b p.l p.g p.s 0 (p.g*h) (p.s*h) 0 0 0 :=
    ⟨le_rfl,by simpa,by simpa,le_rfl,le_rfl,by linarith,le_rfl⟩
  have hu' : Trap p.d w w 0 0 (max c 0) :=
    ⟨hw,le_rfl,le_rfl,by ring,mul_nonneg p.dp.le hw,le_max_right _ _,max_le hu hw⟩
  have he : vec (a+h+w) z t (-w) w c = (x + -y) + u := by
    ext i
    fin_cases i <;> simp [x,y,u,vec,min_add_max]
  rw [he]
  refine (p.add _ _).trans ((add_le_add (p.add x (-y)) (p.cost_trap hu')).trans ?_)
  rw [p.neg]
  unfold x y
  linarith only [p.cost_base hx',p.cost_base hy,mul_le_mul_of_nonneg_right p.cost hh]

#print axioms bind_output
end Shape
end
end GlobalEnvZ.Nine
