import NetFixedBox
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fixed

theorem above {b : ℝ} (hb : 3/5 ≤ b) :
    Robust.good (rates b,1,3.2,500) := by
  have hk : ∀ i, 0 < rates b i := by intro i; fin_cases i <;> norm_num [rates]; linarith
  · obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk (by norm_num : (0:ℝ) < 1)
      (by norm_num : (0:ℝ) < 3.2) (by norm_num : (0:ℝ) < 500)
    let a : Prices (rates b) p :=
      ⟨130/(b*p 3),10/(2*p 0),div_pos (by norm_num) (mul_pos (by linarith) (hp.1 3)),
        div_pos (by norm_num) (mul_pos (by norm_num) (hp.1 0)),by
          norm_num [rates]
          have pb : 0 < b := by linarith
          have pp := hp.1 3
          field_simp,by
          norm_num [rates]
          have pp := hp.1 0
          field_simp⟩
    refine donor_global hk (by norm_num) (by norm_num) (by norm_num) hp a weights (B := 160)
      (by norm_num) (by norm_num [cycle,rates]) ?_ ?_
    · norm_num
      exact check hb hp a (Or.inl rfl)
    · norm_num
      exact check hb hp a (Or.inr rfl)


theorem threshold {b : ℝ} (hb : 10 ≤ b) :
    Robust.good (rates b,1,3.2,500) ∧
    ∀ p, Growth.PositiveSteady (rates b) 1 3.2 500 p →
      35*(3.2:ℝ) ≤ 500 ∧ 0.24*500 ≤ V p ∧ V p ≤ 0.28*500 ∧ 19*p 0 ≤ p 7 := by
  refine ⟨above (by linarith),?_⟩
  intro p hp
  obtain ⟨l,h,r,_⟩ := range hb hp
  norm_num
  exact ⟨l,h,r⟩
end Fixed
#print axioms Fixed.threshold
end
end GlobalEnvZ.Crossing.Net
