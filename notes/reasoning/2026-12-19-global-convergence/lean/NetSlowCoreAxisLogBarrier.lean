import NetSlowCoreAxisLogPath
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



def logBarrier (P D : ℝ) (p f : Fin 4 → ℝ) :=
  16*P*Real.log D-∑ i, p i*Real.log (f i)

theorem barrier_peak (pp : 0 < P) (pd : 0 < D) (du : D ≤ 1)
    (pc : 0 < c) (pl : 0 < L) {p f g : Fin 4 → ℝ}
    (pn : ∀ i, 0 ≤ p i) (pu : ∀ i, p i ≤ P)
    (pf : ∀ i, 0 < f i) (top : ∃ j, D ≤ f j)
    (rate : d ≤ L)
    (drift : ∀ i j, chainEdge i j → c*(f i/f j)-L ≤ ∑ a, p a*(g a/f a))
    (eq : 16*P*(d/D) = ∑ a, p a*(g a/f a)) :
    logBarrier P D p f ≤ 12*P*Real.log (1+(16*P*L+L)/c) := by
  let C := 1+(16*P*L+L)/c
  have one : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have h (i j) (e : chainEdge i j) : D*(f i/f j) ≤ C := by
    have r := drift i j e
    rw [← eq,← mul_div_assoc (16*P),le_div_iff₀ pd] at r
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply (le_div_iff₀ pc).mpr
    linarith only [r,mul_le_mul_of_nonneg_left du pl.le,mul_le_mul_of_nonneg_left rate pp.le]
  have each (i) : 4*P*Real.log D-p i*Real.log (f i) ≤ 3*P*Real.log C := by
    have l := mul_le_mul_of_nonneg_left (chain_log f pf pd h top i) (pn i)
    linarith only [l,mul_le_mul_of_nonpos_right (pu i) (Real.log_nonpos pd.le du),
      mul_le_mul_of_nonneg_right (pu i) (Real.log_nonneg one)]
  unfold logBarrier
  rw [Fin.sum_univ_four]
  linarith only [each 0,each 1,each 2,each 3]

#print axioms barrier_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
