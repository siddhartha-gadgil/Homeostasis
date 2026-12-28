import NetSlowCoreAbundantResidual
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



def rateBox (P L : ℝ) : Set (Fin 11 → ℝ) :=
  {q | (∀ i, q i ∈ Icc (0:ℝ) (P+L)) ∧
    1 ≤ P*q 0 ∧ 1 ≤ P*q 1 ∧ 1 ≤ P*q 2 ∧ q 2 ≤ P*q 3 ∧ 1 ≤ P*q 4 ∧ 1 ≤ P*q 10 ∧
    4*q 6 ≤ q 5 ∧ q 7+q 8 ≤ 1 ∧ q 5*q 7*q 8 = q 6}

theorem rate_compact (P L : ℝ) : IsCompact (rateBox P L) := by
  have b : IsCompact (univ.pi (fun _ : Fin 11 => Icc (0:ℝ) (P+L))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply b.of_isClosed_subset
  · unfold rateBox
    simp only [ofPred_and,ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
    repeat' first | apply IsClosed.inter | apply isClosed_le | apply isClosed_eq
    all_goals fun_prop
  exact fun _ h i _ => h.1 i

theorem transfer_params (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    let τ := transferTime k R
    let σ := τ*k 7
    let α := τ*(k 5*R)
    0 ≤ σ ∧ 0 ≤ α ∧ σ+α ≤ 1 ∧ transferLag k R*σ*α = τ := by
  have b := hk 5
  have i := hk 6
  have j := hk 7
  dsimp only [transferTime,transferLag]
  refine ⟨by positivity,by positivity,?_,?_⟩
  · field_simp
    linarith only [i]
  field_simp

#print axioms rate_compact
#print axioms transfer_params
end
end GlobalEnvZ.Crossing.Net.SlowCore
