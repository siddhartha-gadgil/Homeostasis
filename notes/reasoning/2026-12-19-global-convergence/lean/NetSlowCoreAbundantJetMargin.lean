import NetSlowCoreAbundantJetMinors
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

def check (A B C D F N O l k : ℝ) : Prop :=
  ∀ i j, 0 ≤ table (numerator B C D F N O l k) (denominator A B C D F O l k) i j

theorem margin (hp : 0 < P) (a : 0 < A) (b : 0 < B) (c : 0 < C)
    (d : 0 < D) (f : 0 < F) (n : 0 < N) (o : 0 < O) (pl : 0 ≤ l)
    (bb : 1 ≤ P*B) (bf : 1 ≤ P*F) (bo : 1 ≤ P*O) :
    (P⁻¹)^6 ≤ table (numerator B C D F N O l k) (denominator A B C D F O l k) 1 0 := by
  have lb : P⁻¹ ≤ B := (inv_le_iff_one_le_mul₀ hp).mpr (by rw [mul_comm]; exact bb)
  have lf : P⁻¹ ≤ F := (inv_le_iff_one_le_mul₀ hp).mpr (by rw [mul_comm]; exact bf)
  have lo : P⁻¹ ≤ O := (inv_le_iff_one_le_mul₀ hp).mpr (by rw [mul_comm]; exact bo)
  have base : (P⁻¹)^3 ≤ O*(B*F) := by
    rw [show (P⁻¹)^3 = P⁻¹*(P⁻¹*P⁻¹) by ring]
    exact mul_le_mul lo (mul_le_mul lb lf (by positivity) b.le) (by positivity) o.le
  have sq := pow_le_pow_left₀ (by positivity) base 2
  rw [← pow_mul] at sq
  apply sq.trans
  simp [table,minor,numerator,denominator,baseZ,baseT]
  rw [pow_two]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr <;> linarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ o.le
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left d.le) b.le

theorem passes_poly {δ : ℝ} (h : check A B C D F N O l k) (hm : 0 ≤ m)
    (low : δ ≤ table (numerator B C D F N O l k) (denominator A B C D F O l k) 1 0) :
    δ ≤ poly A B C D F N O l k m 1 ∧ ∀ i, 0 ≤ poly A B C D F N O l k m i := by
  have z : denominator A B C D F O l k 6 = 0 := rfl
  unfold poly
  constructor
  · rw [expansion _ _ z]
    apply low.trans
    have e := Finset.single_le_sum (f := fun j : Fin 11 =>
      table (numerator B C D F N O l k) (denominator A B C D F O l k) 1 j*m^j.val)
      (fun j _ => mul_nonneg (h 1 j) (pow_nonneg hm _)) (Finset.mem_univ (0 : Fin 11))
    simpa only [Fin.val_zero,pow_zero,mul_one] using e
  intro i
  rw [expansion _ _ z]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (h i j) (pow_nonneg hm _)

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.margin
#print axioms PhaseJet.GrowthTest.passes_poly
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
