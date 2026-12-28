import NetSlowCoreAbundantJetExitCompare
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

theorem exit_test (pw : 1 ≤ P) (h : q ∈ rateBox P L)
    (n : 0 ≤ N) (bc : q 1+q 2 ≤ N+q 10)
    (cond : q 0 ≤ 6*q 4 ∨ q 2 ≤ q 4 ∨ q 4 ≤ 2*q 3) :
    passes ((P⁻¹)^6) q (N+q 0/3) := by
  obtain ⟨a,b,c,d,f,o⟩ := box_positive pw h
  have w := times h
  have pn : 0 < N+q 0/3 := by positivity
  have ck := (check_iff a.le b.le c.le d.le f.le pn.le o.le (w.hv.trans w.ord) w.hv).mpr
    (exit_score a b.le c.le d.le f n o w.hv w.ord bc cond)
  rw [w.add,w.mul] at ck
  have lo := margin (zero_lt_one.trans_le pw) a b c d f pn o (h.1 5).1
    h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 (k := q 5*q 6)
  unfold passes test
  rw [eq _ _ w]
  exact passes_poly ck (h.1 9).1 lo

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.exit_test
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
