import RegulatorGlobal
import ChemicalExamples

namespace GlobalEnvZ.Regulator
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
noncomputable section

variable {k : Nine.Rates} {x : Species} {m E R : ℝ}

theorem exists_steady (h : Order k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] := by
  rcases hm.eq_or_lt with hm|hm
  · subst m
    exact closed_exists (h.config (le_refl (G k))).witness he (hy rfl)
  · obtain ⟨x,hx⟩ := Growth.equilibrium_exists h.pos hm he hr
    exact ⟨x,hx,Critical.equilibrium_totals hm x hx.2⟩

theorem totals (h : Order k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R) (bound : G k ≤ k 5*(R-E-Growth.Y k)) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Chemical.Stable k m E R x := by
  obtain ⟨x,hx,tx⟩ := exists_steady h hm he hr hy
  let q := h.config (le_refl (G k))
  have hc : k 8*x 6 ≤ Lmax k := capture h.pos hm hx q.test.old.ja q.test.old.flux
  have hl : x 6 ≤ Growth.Y k := by
    rw [setpoint q.witness]
    exact (le_div_iff₀' (h.pos 8)).mpr hc
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  simp [envzCons] at t0 t1
  have le : R-E-Growth.Y k ≤ x 4 := by
    linarith only [t0,t1,hl,hx.1 0,hx.1 1,hx.1 2,hx.1 3]
  exact ⟨x,hx,tx,rate_order h hm he hr hx tx
    (bound.trans (mul_le_mul_of_nonneg_left le (h.pos 5).le))⟩

open Chemical (sample)

/-- The regulator is 35 times as abundant as the sensor. -/
theorem sample_growth {I : ℝ} (hi : 0 < I) (hm : 0 ≤ m) :
    let k := sample I (1/120)
    ∃ x, Growth.PositiveSteady k m 1 35 x ∧ envzCons x = ![1,35] ∧ Chemical.Stable k m 1 35 x := by
  let k := sample I (1/120)
  have h : Order k := ⟨Chemical.sample_order hi (by norm_num),by norm_num [k,sample]⟩
  have hy : Growth.Y k = 8 := by norm_num [Growth.Y,envzACRValue,k,sample]
  have hg : G k = 15/11 := by norm_num [G,threshold,delta,k,sample,max_def]
  apply totals h hm one_pos (by norm_num)
  · intro _
    rw [hy]
    norm_num
  · rw [hy,hg,show k 5 = 1 by rfl]
    norm_num

#print axioms totals
#print axioms sample_growth
end
end GlobalEnvZ.Regulator
