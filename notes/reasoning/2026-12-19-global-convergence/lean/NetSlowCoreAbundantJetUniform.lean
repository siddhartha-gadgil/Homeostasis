import NetSlowCoreAbundantJetMargin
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

def rateCheck (k : Nine.Rates) (R : ℝ) :=
  check (k 0) (k 1) (k 2) (k 3) (k 4) (k 9) (k 10)
    (transferLag k R) (transferLag k R*transferTime k R)

theorem actual_times (hk : ∀ i, 0 < k i) (hr : 0 < R) (m : ℝ) :
    let q := pooledRates k m R
    0 < transferLag k R ∧ Times q (slow q) (fast q) := by
  intro q
  have b := hk 5
  have i := hk 6
  have j := hk 7
  have a : 0 < q 5 := by change 0 < transferLag k R; unfold transferLag; positivity
  have t : 0 < q 6 := by change 0 < transferTime k R; unfold transferTime; positivity
  have l : 4*q 6 ≤ q 5 := by
    change 4*transferTime k R ≤ transferLag k R
    unfold transferTime transferLag
    field_simp
    linarith only [sq_nonneg (k 5*R-k 7),sq_nonneg (k 6),mul_pos i (add_pos (mul_pos b hr) j)]
  have p : 0 ≤ gap q := Real.sqrt_nonneg _
  have e : (gap q)^2 = q 5*(q 5-4*q 6) := Real.sq_sqrt (mul_nonneg a.le (sub_nonneg.mpr l))
  have le : gap q ≤ q 5 := by nlinarith [mul_pos a t]
  refine ⟨a,?_⟩
  unfold slow fast
  constructor <;> linarith only [a,p,le,e]

theorem all_growth (hk : ∀ i, 0 < k i) (win : ExchangeWindow k P)
    (hr : 0 < R) (hm : 0 ≤ m) (test₀ : rateCheck k R) :
    passes ((P⁻¹)^6) (pooledRates k m R) (k 9) := by
  obtain ⟨pl,w⟩ := actual_times hk hr m
  have a := margin (zero_lt_one.trans_le win.unit) (hk 0) (hk 1) (hk 2) (hk 3)
    (hk 4) (hk 9) (hk 10) pl.le win.b win.fi win.oi (k := transferLag k R*transferTime k R)
  unfold passes test
  rw [eq _ _ w]
  exact passes_poly test₀ hm a

theorem uniform_global (pw : 1 ≤ P) (B : ℝ) :
    ∃ H > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P →
      k 0 ≤ P → k 1 ≤ P → k 2 ≤ P → k 3 ≤ P → k 9 ≤ P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      H*E ≤ R → (k 8*E ≤ B ∨ 3*(k 2*k 4) ≤ 2*(k 3+k 4)*(k 2+(k 3+k 4))) →
      rateCheck k R → Cut.ClassGlobal k m E R := by
  have pp := zero_lt_one.trans_le pw
  obtain ⟨H,ph,g⟩ := global_test pw B (δ := (P⁻¹)^6) (by positivity)
  refine ⟨H,ph,?_⟩
  intro k m E R hk win a b c d n o he hr hm hy big cond check₀
  exact g hk win a b c d n o he hr hm hy big cond (all_growth hk win hr hm check₀)

end GrowthTest
end PhaseJet
#print axioms PhaseJet.GrowthTest.all_growth
#print axioms PhaseJet.GrowthTest.uniform_global
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
