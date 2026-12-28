import NetSlowCoreAbundantJetExitBlend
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

theorem fast_interval (a : 0 < A) (b : 0 ≤ B) (d : 0 ≤ D) (f : 0 < F)
    (v : 0 ≤ V) (l : V ≤ U) (fc : F ≤ C) (ak : A ≤ 6*F) (bc : B+C ≤ K) :
    0 ≤ single A B C D F (A/3) K (U+V) (U*V) := by
  have c := sub_nonneg.mpr fc
  have o := sub_nonneg.mpr bc
  have u := sub_nonneg.mpr l
  have e : K-(B+C)+B+C = K := by ring
  have mid : 0 ≤ single (3*F) B C D F (3*F/3) K (U+V) (U*V) := by
    simpa only [sub_add_cancel,e,show 3*F/3 = F by ring] using shift_mid b c d f.le o u v
  have p : 0 < 3*F := by positivity
  rcases le_total A (3*F) with small|large
  · have z := zero_endpoint b (f.le.trans fc) d f.le (show 0 ≤ (0:ℝ)/3 by norm_num)
      ((add_nonneg b (f.le.trans fc)).trans bc) (v.trans l) v
    have cross := cross_low b c d f.le o u v
    simp only [sub_add_cancel,e,zero_mul,one_mul] at cross
    have r := blend (div_nonneg a.le p.le) ((div_le_one p).mpr small) z mid
      (by simpa only [zero_div,show 3*F/3 = F by ring] using cross)
    simpa only [mul_zero,zero_add,div_mul_cancel₀ _ p.ne'] using r
  have top : 0 ≤ single (6*F) B C D F (6*F/3) K (U+V) (U*V) := by
    simpa only [sub_add_cancel,e,show 6*F/3 = 2*F by ring] using shift_top b c d f.le o u v
  have cross := cross_high b c d f.le o u v
  simp only [sub_add_cancel,e,one_mul] at cross
  have r := blend (div_nonneg (sub_nonneg.mpr large) p.le)
    ((div_le_one p).mpr (by linarith only [ak])) mid top
    (by simpa only [show 3*F/3 = F by ring,show 6*F/3 = 2*F by ring] using cross)
  rwa [show (1-(A-3*F)/(3*F))*(3*F)+(A-3*F)/(3*F)*(6*F) = A by field_simp; ring] at r

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.fast_interval
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
