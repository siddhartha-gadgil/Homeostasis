import NetSlowCoreAxisLogDissipation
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}

structure LogScale (k : Nine.Rates) (θ c P p a b : ℝ) : Prop where
  cp : 0 < c
  unit : 1 ≤ P
  theta : c ≤ θ
  high : θ ≤ 1
  one : c ≤ 1
  off : c ≤ θ*p
  adp : c ≤ a
  atp : c ≤ b
  po : p ≤ P
  pa : a ≤ P
  pb : b ≤ P
  load : k 1*Sensor.ratio k ≤ P
  arm : c ≤ θ*p*(k 9+k 10)
  link : c ≤ k 1
  side : c ≤ k 2*Critical.τ k
  oh : p*(k 9+k 10) = a*(k 8*Growth.Y k)
  az : a*k 0 = k 1
  zt : b*(k 3+k 4) = k 2*Critical.τ k

def logMass (θ p a b : ℝ) : Fin 4 → ℝ := ![θ*p,a,1,b]

def logRead (θ ε : ℝ) (X : Copy.Rows) : Fin 4 → ℝ :=
  ![(X 4/θ+ε)/3,(X 2+ε)/3,(X 1+ε)/3,(X 3+ε)/3]

theorem LogScale.bounds (s : LogScale k θ c P p a b) (i : Fin 4) :
    c ≤ logMass θ p a b i ∧ logMass θ p a b i ≤ P := by
  have pt := s.cp.trans_le s.theta
  have pp := pos_of_mul_pos_right (s.cp.trans_le s.off) pt.le
  fin_cases i
  · exact ⟨s.off,(mul_le_of_le_one_left pp.le s.high).trans s.po⟩
  · exact ⟨s.adp,s.pa⟩
  · exact ⟨s.one,s.unit⟩
  exact ⟨s.atp,s.pb⟩

theorem log_read_bounds {X : Copy.Rows} (pt : 0 < θ) (le : ε ≤ 1)
    (bx : ∀ i, 0 ≤ X i ∧ X i ≤ 2) (h : X 4 ≤ 2*θ) (i : Fin 4) :
    ε/3 ≤ logRead θ ε X i ∧ logRead θ ε X i ≤ 1 := by
  have d : X 4/θ ≤ 2 := (div_le_iff₀ pt).mpr h
  have n := div_nonneg (bx 4).1 pt.le
  fin_cases i <;> norm_num [logRead] <;> constructor <;>
    linarith only [d,n,le,bx 2,bx 1,bx 3]

#print axioms LogScale.bounds
#print axioms log_read_bounds

end
end GlobalEnvZ.Crossing.Net.SlowCore
