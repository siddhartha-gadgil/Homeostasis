import NetSlowCoreAbundantJetEscape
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

set_option maxHeartbeats 2500000 in
theorem interpolate {M : ℝ} (a : 0 < A) (le : A ≤ M)
    (zero : 0 ≤ single 0 B C D F N O l k) (hi : 0 ≤ single M B C D F N O l k) :
    0 ≤ single A B C D F N O l k := by
  have e : M*single A B C D F N O l k =
      A*single M B C D F N O l k+(M-A)*single 0 B C D F N O l k := by
    simp [single,numerator,denominator,baseT,baseZ]
    ring
  exact nonneg_of_mul_nonneg_right ((add_nonneg
    (mul_nonneg a.le hi) (mul_nonneg (sub_nonneg.mpr le) zero)).trans e.ge) (a.trans_le le)

theorem catalytic (a : 0 < A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D)
    (f : 0 ≤ F) (n : 0 ≤ N) (v : 0 ≤ V) (l : V ≤ U)
    (ao : A ≤ O) (fo : F ≤ O) (cond : A ≤ F ∨ C ≤ F ∨ F ≤ 2*D) :
    0 ≤ single A B C D F N O (U+V) (U*V) := by
  have z := zero_endpoint b c d f n (f.trans fo) (v.trans l) v
  rcases cond with small|cond
  · apply interpolate a small z
    simpa only [add_sub_cancel] using atp_endpoint b c d f n (sub_nonneg.mpr fo) (v.trans l) v
  apply interpolate a ao z
  rcases cond with h|h
  · simpa only [add_sub_cancel,sub_add_cancel] using
      slow_capture b c d (sub_nonneg.mpr h) n (sub_nonneg.mpr fo) (sub_nonneg.mpr l) v
  simpa only [add_sub_cancel,sub_add_cancel] using
    fast_release b c (show 0 ≤ D-F/2 by linarith only [h]) f n (sub_nonneg.mpr fo)
      (sub_nonneg.mpr l) v

theorem dissociation (a : 0 < A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D)
    (f : 0 ≤ F) (o : 0 ≤ O) (v : 0 ≤ V) (l : V ≤ U)
    (fo : F+O ≤ N) (cond : A ≤ 6*F ∨ C ≤ F ∨ F ≤ 2*D) :
    0 ≤ single A B C D F N O (U+V) (U*V) := by
  have n := sub_nonneg.mpr fo
  have e : N-(F+O)+F+O = N := by ring
  rcases cond with small|h|h
  · apply interpolate a small (zero_endpoint b c d f ((add_nonneg f o).trans fo) o (v.trans l) v)
    simpa only [e,sub_add_cancel] using escape_endpoint b c d f n o (sub_nonneg.mpr l) v
  · simpa only [add_sub_cancel,e,sub_add_cancel] using
      escape_capture a.le b c d (sub_nonneg.mpr h) n o (sub_nonneg.mpr l) v
  simpa only [e,sub_add_cancel] using
    escape_release a.le b c (show 0 ≤ D-F/2 by linarith only [h]) f n o (sub_nonneg.mpr l) v

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.catalytic
#print axioms PhaseJet.GrowthTest.dissociation
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
