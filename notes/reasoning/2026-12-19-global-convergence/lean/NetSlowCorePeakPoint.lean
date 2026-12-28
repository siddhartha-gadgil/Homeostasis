import NetSlowCorePeakGap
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

def point5 (M : ℝ) (z : Species) : Species :=
  ![z 0/M,z 1/M,z 2/M,0,0,0,z 6/M,z 7/M]

theorem point_mem (pm : 0 < M) (bd : mag5 u ≤ M) : point5 M u ∈ Icc (-1:Species) 1 := by
  obtain ⟨a,b,c,d,e⟩ := mag_rows _ bd
  have f (x : ℝ) (h : |x| ≤ M) : -1 ≤ x/M ∧ x/M ≤ 1 := by
    obtain ⟨l,r⟩ := abs_le.mp h
    exact ⟨(le_div_iff₀ pm).mpr (by linarith),(div_le_iff₀ pm).mpr (by linarith)⟩
  constructor <;> intro i <;> fin_cases i <;> simp [point5] <;>
    first | exact (f _ a).1 | exact (f _ b).1 | exact (f _ c).1 | exact (f _ d).1 |
      exact (f _ e).1 | exact (f _ a).2 | exact (f _ b).2 | exact (f _ c).2 |
      exact (f _ d).2 | exact (f _ e).2

theorem point_mag (pm : 0 < M) (bd : mag5 u = M) : mag5 (point5 M u) = 1 := by
  simp [point5,mag5,size,abs_div,abs_of_pos pm,← add_div,div_eq_iff pm.ne']
  exact bd

theorem point_energy (pm : 0 < M) (u : Species) :
    tiltedEnergy k p (point5 M u)*M^2 = tiltedEnergy k (p*M) u := by
  simp [tiltedEnergy,point5,chain,mobile,Cut.total]
  field_simp

theorem point_decay (pm : 0 < M) (u : Species) :
    decay k m p (point5 M u)*M^2 = decay k m (p*M) u := by
  simp [decay,point5,chain,loss3,mobile,Cut.total]
  field_simp

theorem point_response (u : Species) : response k (point5 M u) = response k u/M := by
  simp [response,point5,mobile]
  ring

theorem peak_seven (k : Nine.Rates) :
    peakOK (seven k) ε m p u v ↔ peakOK k ε m p u v := by
  simp [peakOK,seven,weight3,tiltedEnergy,decay,loss3,chain,response]

#print axioms point_decay

end
end GlobalEnvZ.Crossing.Net.SlowCore
