import DualClosed
import DualSmall
import DualMiddle
import DualUpper

namespace GlobalEnvZ.Priced.Dual
open Nine Set Delivery LeanTheory.CRN.Design
open Equal (rates)
noncomputable section

theorem square {J G I : ℝ} (hi : 0 ≤ I) (hg : G ∈ Icc (0:ℝ) 1)
    (hj : J ∈ Icc (0:ℝ) 1) : Nonempty (Control 1 J G I) := by
  obtain ⟨g0,g1⟩ := hg
  obtain ⟨j0,j1⟩ := hj
  rcases le_total (1/4) G with high|low
  · refine ⟨box Upper.cert 0 8 2 8 ?_ ?_ hi
      (Upper.complete 0 (by norm_num))
      (Upper.complete 1 (by norm_num))
      (Upper.complete 2 (by norm_num))
      (Upper.complete 3 (by norm_num))
      (Upper.complete 4 (by norm_num))
      (Upper.complete 5 (by norm_num))
      (Upper.complete 6 (by norm_num))⟩
    all_goals (norm_num [Set.mem_Icc]; constructor <;> linarith)
  rcases le_total J (1/8) with small|middle
  · refine ⟨box Small.cert 0 1 0 2 ?_ ?_ hi
      (Small.complete 0 (by norm_num))
      (Small.complete 1 (by norm_num))
      (Small.complete 2 (by norm_num))
      (Small.complete 3 (by norm_num))
      (Small.complete 4 (by norm_num))
      (Small.complete 5 (by norm_num))
      (Small.complete 6 (by norm_num))⟩
    all_goals (norm_num [Set.mem_Icc]; constructor <;> linarith)
  · refine ⟨box Middle.cert 1 8 0 2 ?_ ?_ hi
      (Middle.complete 0 (by norm_num))
      (Middle.complete 1 (by norm_num))
      (Middle.complete 2 (by norm_num))
      (Middle.complete 3 (by norm_num))
      (Middle.complete 4 (by norm_num))
      (Middle.complete 5 (by norm_num))
      (Middle.complete 6 (by norm_num))⟩
    all_goals (norm_num [Set.mem_Icc]; constructor <;> linarith)

/-- At zero growth above threshold, the transfer rates and both association
rates can be chosen independently of one another and the protein totals. -/
theorem closed_transfer {b I J l E R : ℝ} (hb : 0 < b) (hi : 0 < I)
    (hj : 0 < J) (hl : 0 < l) (he : 0 < E) (hr : 1/l < R) :
    ∃ x, Growth.PositiveSteady (rates b I J l) 0 E R x ∧ envzCons x = ![E,R] ∧
      x 6 = 1/l ∧ Chemical.Stable (rates b I J l) 0 E R x :=
  closed_of_square hb hi hj hl he hr (fun _ => square hi.le)

#print axioms square
#print axioms closed_transfer
end
end GlobalEnvZ.Priced.Dual
