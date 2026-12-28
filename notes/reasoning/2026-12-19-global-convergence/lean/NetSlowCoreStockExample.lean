import NetSlowCoreStockFamily
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}

def pairCut := min (1/30000 : ℝ) (bandCut (pairRates 1 1) (1/500) 60)

theorem pairCut_pos : 0 < pairCut :=
  lt_min (by norm_num) (band_pos (pair_pos zero_lt_one zero_lt_one)
    (by norm_num : (0:ℝ) < 1/500) (by norm_num : (0:ℝ) < 60)).2.2.2

theorem pair_flux {i j : ℝ} (pj : 0 < j) : pairRates i j 7*pairState i j 5 = 1 :=
  by change j*(1/j) = 1; field_simp

set_option maxHeartbeats 1200000 in
theorem pair_global {i j : ℝ} (pi : 0 < i) (pj : 0 < j) (small : j < pairCut) :
    Cut.ClassGlobal (pairRates i j) 0 (7+i/j+1/j) (3+1/j) := by
  obtain ⟨tiny,slow⟩ := lt_min_iff.mp small
  have y : Growth.Y (pairRates i j) = 1 := by norm_num [Growth.Y,envzACRValue,pairRates]
  have cap : stockCap (pairRates i j) 0 (7+i/j+1/j) (pairState i j) ≤ 60 := by
    rw [pair_cap pj]
    linarith
  have loss := mul_le_mul_of_nonneg_left cap pj.le
  apply stock_global (l := 1/500) (B := 60) (pair_pos pi pj) (by positivity) (by positivity)
    le_rfl (by intro; rw [y]; linarith [show 0 < 1/j by positivity])
    (pair_pool pi pj) (pair_eq pj) (by norm_num) (by norm_num)
  · change (1:ℝ)/500 ≤ 1*2
    norm_num
  · change (1:ℝ)*2 ≤ 60
    norm_num
  · norm_num
  · change (1:ℝ)/500 ≤ 1*1
    norm_num
  · exact (one_mul _).le.trans cap
  · rw [mul_sub,pair_flux pj]
    change (4:ℝ)*60*(1/500) ≤ 1*(1-j*stockCap (pairRates i j) 0 (7+i/j+1/j) (pairState i j))
    linarith only [loss,tiny]
  · change 1*(j*stockCap (pairRates i j) 0 (7+i/j+1/j) (pairState i j)) ≤ 1*(1/500)
    linarith only [loss,tiny]
  apply lt_of_le_of_lt (min_le_left _ _)
  have eq : bandCut (pairRates i j) (1/500) 60 = bandCut (pairRates 1 1) (1/500) 60 := by
    simp only [bandCut,bandEps,bandCoeff,dampFloor,dampTop,weight3,pairRates]
    simp
  rw [eq]
  exact slow

#print axioms pairCut_pos
#print axioms pair_flux
#print axioms pair_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
