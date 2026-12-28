import NetSlowCoreAbundantCompact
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



def splitFamily : Set (ℝ → ℝ) :=
  {φ | φ 0 = 0 ∧ ∀ r s, r ≤ s → φ r ≤ φ s ∧ φ s-φ r ≤ s-r}

theorem split_lip {φ : ℝ → ℝ} (h : φ ∈ splitFamily) (r s : ℝ) :
    |φ r-φ s| ≤ |r-s| := by
  rcases le_total r s with le|le
  · obtain ⟨a,b⟩ := h.2 r s le
    rw [abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonpos (sub_nonpos.mpr le)]
    linarith only [b]
  obtain ⟨a,b⟩ := h.2 s r le
  rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg (sub_nonneg.mpr le)]
  exact b

theorem split_compact : IsCompact splitFamily := by
  have h : IsCompact (univ.pi (fun r : ℝ => Icc (-|r|) |r|)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply h.of_isClosed_subset
  · unfold splitFamily
    simp only [ofPred_and,ofPred_forall]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
    refine isClosed_iInter fun r => isClosed_iInter fun s => ?_
    refine isClosed_iInter fun _ => ?_
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    exact isClosed_le (by fun_prop) continuous_const
  intro φ hφ r _
  have b := split_lip hφ r 0
  rw [hφ.1,sub_zero,sub_zero] at b
  exact abs_le.mp b

#print axioms split_lip
#print axioms split_compact
end
end GlobalEnvZ.Crossing.Net.SlowCore
