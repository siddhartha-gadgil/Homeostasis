import NetFast
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fast
variable {v : ℝ}
theorem budget (pv : 0 < v) (hv : v ≤ 0.3) :
    (1+1/(rates v v 7))*(3.21+v) ≤ 1*cycle (rates v v)*160 := by
  norm_num [rates,cycle] at hv ⊢
  have l : (1:ℝ)/136 ≤ (1+(1332/10+v))/((1352/10+v)*(1332/10+v)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have t : (1:ℝ)/134 ≤ 1/(1332/10+v) := one_div_le_one_div_of_le (by positivity) (by linarith)
  norm_num at l t
  linarith

set_option maxHeartbeats 1600000 in
theorem eq (pv : 0 < v) : Growth.PositiveSteady (rates v v) 1 (3.21+v) 500 (state v) := by
  constructor
  · intro i; fin_cases i <;> norm_num [state]; positivity
  intro i
  change velocity (rates v v) 1 (3.21+v) 500 (state v) i = 0
  fin_cases i <;> norm_num [velocity,envz_field,rates,state] <;> field_simp <;> ring

theorem fast_global (pv : 0 < v) (hv : v ≤ 0.3) :
    35*(3.21+v) ≤ 500 ∧ V (state v) = 0.2604*500 ∧ state v 7 = 20*state v 0 ∧
    Robust.good (rates v v,1,3.21+v,500) := by
  have hk : ∀ i, 0 < rates v v i := by intro i; fin_cases i <;> norm_num [rates] <;> positivity
  refine ⟨by norm_num at hv ⊢; linarith,by norm_num [V,state],by norm_num [state],
    donor_global hk (by norm_num) (by positivity) (by norm_num) (eq pv) (prices v v pv)
      weights (B := 160) (by norm_num) (budget pv hv) ?_ ?_⟩
  · convert interpolate pv hv (Or.inl rfl) using 1
    norm_num
  · convert interpolate pv hv (Or.inr rfl) using 1
    norm_num

end Fast
#print axioms Fast.fast_global
end
end GlobalEnvZ.Crossing.Net
