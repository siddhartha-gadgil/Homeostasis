import NetSlowCoreAxisTrap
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

theorem passage_time (hk : ∀ i, 0 < k i) (ps : 0 < s) (pd : 0 < δ)
    (fast : s ≤ speed k E R) (small : E ≤ Growth.Y k)
    (near : Growth.Y k-δ*Growth.Y k/4 ≤ R)
    (eq : L = k 5*(R-Growth.Y k+δ*Growth.Y k/2)) (w : Passage k L) :
    0 < L ∧ w.p-w.a ≤ (2+8/δ)/s := by
  have y := Growth.Y_pos hk
  have j := hk 7
  have b := hk 5
  have v : 0 < R-Growth.Y k+δ*Growth.Y k/2 := by linarith only [near,mul_pos pd y]
  have pL : 0 < L := eq.symm ▸ mul_pos b v
  have h : R+E ≤ (1+8/δ)*(R-Growth.Y k+δ*Growth.Y k/2) := by
    field_simp
    linarith only [near,mul_le_mul_of_nonneg_left small pd.le,mul_pos pd (mul_pos pd y)]
  have a := fast.trans (min_le_left _ _)
  have f := fast.trans (min_le_right _ _)
  rw [le_div_iff₀ (add_pos (hk 6) j)] at f
  have t : s*(k 6+k 7) ≤ (1+8/δ)*L*k 7 := by
    rw [eq]
    linarith only [f,mul_le_mul_of_nonneg_left h (mul_pos b j).le]
  have d := w.fromDonor
  have r := w.fromTransfer
  have i : L*k 7*(w.p-w.a) = L+k 6+k 7 := by
    linear_combination L*r+(k 6+k 7)*d
  refine ⟨pL,?_⟩
  rw [le_div_iff₀ ps]
  apply le_of_mul_le_mul_left _ (mul_pos pL j)
  linarith only [t,mul_le_mul_of_nonneg_left a pL.le,congrArg (fun x => s*x) i]

#print axioms passage_time
end
end GlobalEnvZ.Crossing.Net.SlowCore
