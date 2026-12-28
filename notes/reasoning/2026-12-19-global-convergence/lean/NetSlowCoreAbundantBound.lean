import NetSlowCoreAbundantBypass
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



def driftWindow (k : Nine.Rates) (m P : ℝ) : Prop :=
  m ≤ P ∧ k 0 ≤ P ∧ k 1 ≤ P ∧ k 2 ≤ P ∧ k 3 ≤ P ∧ k 4 ≤ P ∧ k 9 ≤ P ∧ k 10 ≤ P

theorem drift_term (n : 0 ≤ a) (h : a ≤ P) (d : |b-c| ≤ M) :
    - (P*M) ≤ a*b-a*c ∧ a*b-a*c ≤ P*M := by
  rw [← mul_sub,← abs_le,abs_mul,abs_of_nonneg n]
  exact mul_le_mul h d (abs_nonneg _) (n.trans h)

theorem drift_flux (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (win : driftWindow k m P)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (bd : ∀ z ∈ S, ∀ i, |z i-v i| ≤ M) (hu : u ∈ S) :
    |netTransfer k u-netTransfer k v| ≤ 2*(P*M) ∧
    |k 7*u 5-k 7*v 5| ≤ 2*(P*M) := by
  obtain ⟨dm,_,_,_,_,df,_,do'⟩ := win
  have q (z) (hz : z ∈ S) : |netTransfer k z-netTransfer k v| ≤ 2*(P*M) := by
    apply pulse_flux hk hs hp hz
    · intro w hw
      simp only [Pi.sub_apply,abs_le]
      constructor <;> linarith only [drift_term (hk 4).le df (bd w hw 2),
        drift_term hm dm (bd w hw 3)]
    intro w hw
    simp only [Pi.sub_apply,abs_le]
    constructor <;> linarith only [drift_term (hk 10).le do' (bd w hw 7),
      drift_term hm dm (bd w hw 4)]
  have j := pulse_complex hs hp hu q
  rw [Pi.sub_apply,abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (hk 7) hm)] at j
  refine ⟨q u hu,?_⟩
  rw [← mul_sub,abs_mul,abs_of_pos (hk 7)]
  linarith only [j,mul_nonneg hm (abs_nonneg (u 5-v 5))]

#print axioms drift_term
#print axioms drift_flux
end
end GlobalEnvZ.Crossing.Net.SlowCore
