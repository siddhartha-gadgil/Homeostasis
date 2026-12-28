import NetSlowCoreAxisTaperBox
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

theorem TimeRows.last {F G : ℝ → Copy.Rows} (h : TimeRows k T ε F G) :
    let f := onTime (taperRows T F)
    let g := onTime (taperVelocity T F G)
    ∀ z ∈ timeSet T, f z 5 ≤ f z 0 → f z 5 ≤ f z 3 → f z 5 ≤ 2 →
      f z 5 ≤ f z 4/1 → -(4/T+ε) ≤ g z 5 := by
  intro f g
  rintro _ ⟨t,ht,rfl⟩ a b _ c
  simp only [f,g,onTime,timePoint,div_one,taperRows,taperVelocity] at *
  obtain ⟨p,l,_⟩ := taper_bounds h.pos ht
  have r : -ε ≤ taper T t*G t 5 := by
    rcases p.eq_or_lt with e|e
    · rw [← e,zero_mul]
      exact neg_nonpos.mpr h.error
    have d (i) (b : 1+taper T t*(F t 5-1) ≤ 1+taper T t*(F t i-1)) :
        F t 5 ≤ F t i := by
      apply le_of_mul_le_mul_left _ e
      linarith only [b]
    have low := h.slow t ht (d 0 a) (d 3 b) (d 4 c)
    linarith only [mul_le_mul_of_nonneg_left low e.le,mul_le_mul_of_nonneg_right l h.error]
  linarith only [r,(abs_le.mp (h.cost ht 5)).1]

#print axioms TimeRows.last
end
end GlobalEnvZ.Crossing.Net.SlowCore
