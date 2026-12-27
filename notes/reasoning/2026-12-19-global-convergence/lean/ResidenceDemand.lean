import ResidenceExchangePool
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

/-- The productive rate per free sensor bounds net phosphate demand. -/
theorem demand_free (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) :
    m*(x 6+x 7) ≤ productive k*x 1 := by
  have a := hx.2 2
  have b := hx.2 3
  have c := hx.2 5
  have d := hx.2 6
  have e := hx.2 7
  norm_num [envz_field] at a b c d e
  have f := hk 4
  have p := hk 3
  have flux : m*(x 6+x 7) ≤ k 4*x 2 := by
    linarith only [b,c,d,e,mul_pos (hk 10) (hx.1 7),
      mul_nonneg hm (hx.1 3).le,mul_nonneg hm (hx.1 5).le]
  apply flux.trans
  unfold productive
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos p f)]
  linarith only [congrArg (fun u => u*k 4) a,mul_nonneg (mul_nonneg hm (hx.1 2).le) f.le]

theorem demand_stock (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R]) :
    (x 0+x 7)/(x 0+x 7+x 1)*productive k*E ≤ productive k*E-m*(x 6+x 7) := by
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have u := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  have q := div_pos (mul_pos (hk 2) (hk 4)) (add_pos (hk 3) (hk 4))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ u]
  linarith only [mul_le_mul_of_nonneg_right (demand_free hk hm hx) u.le,
    mul_le_mul_of_nonneg_left (show x 0+x 7+x 1 ≤ E by linarith only [t,hx.1 2,hx.1 3,hx.1 5])
      (mul_pos (show 0 < productive k from q) (hx.1 1)).le]

#print axioms demand_free
#print axioms demand_stock
end
end GlobalEnvZ.Residence
