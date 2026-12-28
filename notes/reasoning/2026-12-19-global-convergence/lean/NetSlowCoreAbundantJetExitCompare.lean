import NetSlowCoreAbundantJetExitInterval
import NetSlowCoreAbundantJetExitRelease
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace PhaseJet
variable {X : Species → Vector}

open Circuit
variable {U V : ℝ}

namespace GrowthTest
variable {A B C D F N O m l k : ℝ}

variable {K T : ℝ}

theorem exit_zero (a : 0 < A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D) (f : 0 ≤ F)
    (v : 0 ≤ V) (l : V ≤ U) (bc : B+C ≤ K)
    (cond : A ≤ 6*F ∨ C ≤ F ∨ F ≤ 2*D) :
    0 ≤ single A B C D F K 0 (U+V) (U*V) := by
  have o := sub_nonneg.mpr bc
  have u := sub_nonneg.mpr l
  have e : K-(B+C)+B+C = K := by ring
  by_cases h : C ≤ F
  · simpa only [sub_add_cancel,add_sub_cancel,e] using zero_capture a.le b c d (sub_nonneg.mpr h) o u v
  by_cases j : F ≤ 2*D
  · simpa only [sub_add_cancel,e] using zero_release a.le b c
      (show 0 ≤ D-F/2 by linarith only [j]) f o u v
  have small := cond.resolve_right (not_or.mpr ⟨h,j⟩)
  apply interpolate a small (zero_endpoint b c d f ((add_nonneg b c).trans bc)
    le_rfl (v.trans l) v)
  simpa only [sub_add_cancel,e] using zero_fast b (sub_nonneg.mpr (le_of_not_ge h)) d f o u v

theorem exit_atp (a : 0 < A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D) (f : 0 ≤ F)
    (v : 0 ≤ V) (l : V ≤ U) (bc : B+C ≤ K) (atp : C ≤ F ∨ F ≤ 2*D) :
    0 ≤ single A B C D F (A/3) K (U+V) (U*V) := by
  have o := sub_nonneg.mpr bc
  have u := sub_nonneg.mpr l
  have e : K-(B+C)+B+C = K := by ring
  have n : 0 ≤ A/3 := by positivity
  rcases le_total A K with small|large
  · apply interpolate a small (zero_endpoint b c d f n ((add_nonneg b c).trans bc) (v.trans l) v)
    rcases atp with h|h
    · simpa only [sub_add_cancel,add_sub_cancel,e] using exit_capture b c d (sub_nonneg.mpr h) n o u v
    simpa only [sub_add_cancel,e] using exit_release b c (show 0 ≤ D-F/2 by linarith only [h]) f n o u v
  rcases atp with h|h
  · simpa only [sub_add_cancel,add_sub_cancel,e] using shift_capture (sub_nonneg.mpr large) b c d
      (sub_nonneg.mpr h) o u v
  simpa only [sub_add_cancel,e] using shift_release (sub_nonneg.mpr large) b c
    (show 0 ≤ D-F/2 by linarith only [h]) f o u v

theorem exit_score (a : 0 < A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D) (f : 0 < F)
    (n : 0 ≤ N) (o : 0 < O) (v : 0 ≤ V) (l : V ≤ U) (bc : B+C ≤ N+O)
    (cond : A ≤ 6*F ∨ C ≤ F ∨ F ≤ 2*D) :
    0 ≤ single A B C D F (N+A/3) O (U+V) (U*V) := by
  apply exit_mix n o
  · exact exit_zero a b c d f.le v l (bc.trans (le_add_of_nonneg_right (by positivity))) cond
  apply Or.elim cond
  · intro small
    rcases le_total F C with h|h
    · exact fast_interval a b d f v l h small bc
    exact exit_atp a b c d f.le v l bc (Or.inl h)
  exact exit_atp a b c d f.le v l bc

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.exit_zero
#print axioms PhaseJet.GrowthTest.exit_atp
#print axioms PhaseJet.GrowthTest.exit_score
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
