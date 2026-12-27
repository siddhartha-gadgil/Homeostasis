import ChemicalBound

namespace GlobalEnvZ.Chemical
open Nine LeanTheory.CRN.Design
noncomputable section

def sample (I k : ℝ) : Nine.Rates := ![2,10,1,5,1,1,I,1/2,k,1,1]

theorem sample_order {I k : ℝ} (hi : 0 < I) (hk : 0 < k) : Order (sample I k) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [sample] <;> assumption
  all_goals norm_num [sample,Lmax,K,cap]

theorem sample_bounds {I k : ℝ} (hi : 0 < I) :
    required (sample I k) ≤ 1/4 ∧ cutoff (sample I k) ≤ 3/10 := by
  have h : max ((1:ℝ)/4-I) 0 ≤ 1/4 := max_le (by linarith) (by norm_num)
  norm_num [required,sample,cutoff,amplification,V,floorRate,K,max_def]
  split_ifs <;> constructor <;> linarith

/-- The same totals work for every positive transfer dissociation rate.
The phosphate supply, other rates and totals stay fixed as I tends to zero. -/
theorem sample_growth {I m E : ℝ} (hi : 0 < I) (hm : 0 ≤ m) (he : 693/50 ≤ E) :
    ∃ x, Growth.PositiveSteady (sample I 1) m E 1 x ∧ envzCons x = ![E,1] ∧
      Stable (sample I 1) m E 1 x := by
  obtain ⟨b,c⟩ := sample_bounds (k := 1) hi
  apply all_growth (sample_order hi one_pos) (by linarith) one_pos c _ hm
  · intro _
    norm_num [Growth.Y,envzACRValue,sample]
  · have ht : residence (sample I 1) (3/10) = 194/5 := by norm_num [residence,sample]
    unfold sufficient
    rw [ht,show sample I 1 5 = 1 by rfl]
    linarith only [b,he]

theorem sample_closed {I : ℝ} (hi : 0 < I) :
    let k := sample I (1/(15*(3499/100)))
    ∃ x, Growth.PositiveSteady k 0 1 35 x ∧ envzCons x = ![1,35] ∧ Stable k 0 1 35 x := by
  let a : ℝ := 1/(15*(3499/100))
  have hy : Growth.Y (sample I a) = 3499/100 := by norm_num [Growth.Y,envzACRValue,sample,a]
  have ht : residence (sample I a) 0 = 37 := by norm_num [residence,sample]
  apply totals (sample_order hi (k := a) (by unfold a; positivity)) le_rfl one_pos
    (by norm_num) (fun _ => by rw [hy]; norm_num)
  right
  refine ⟨rfl,?_⟩
  unfold closedBound
  rw [ht,hy,show sample I a 7 = 1/2 by rfl,show sample I a 10 = 1 by rfl]
  linarith only [(sample_bounds (k := a) hi).1]

#print axioms sample_growth
#print axioms sample_closed
end
end GlobalEnvZ.Chemical
