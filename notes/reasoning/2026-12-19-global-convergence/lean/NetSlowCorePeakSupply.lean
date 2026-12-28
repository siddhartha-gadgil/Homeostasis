import NetSlowCorePeakCollapse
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


def inflow (k : Nine.Rates) (m E : ℝ) (v : Species) := m*E+k 7*v 5

def baseRate (k : Nine.Rates) (B : ℝ) :=
  2*(k 1+k 2+B)*(k 0+B)/k 1

theorem base_pos (hk : ∀ i, 0 < k i) (pb : 0 < B) : 0 < baseRate k B := by
  have a := hk 0
  have b := hk 1
  have c := hk 2
  unfold baseRate
  positivity

set_option maxHeartbeats 1200000 in
theorem base_supply (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m) (mb : m ≤ B)
    (hv : v ∈ pool E R) (hp : Growth.PositiveSteady k m E R v)
    (slow : 2*(k 1+k 2+B)*speed k E R ≤ k 1*k 10) :
    inflow k m E v ≤ baseRate k B*v 0 ∧ k 8*v 6 ≤ baseRate k B*(1+k 9/k 10) := by
  have n := hp.1
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have nb := hm.trans mb
  have pc : 0 < k 1+k 2+B := by positivity
  have a := hp.2 0
  have b := hp.2 1
  have c := hp.2 6
  have d := hp.2 7
  simp [envz_field] at a b c d
  have h : k 10*v 7 ≤ k 7*v 5 := by
    linarith only [c,d,mul_nonneg hm (n 6).le,mul_nonneg hm (n 7).le]
  have l : k 1*v 1 ≤ (k 0+B)*v 0+m*v 7 := by
    linarith only [a,d,mul_le_mul_of_nonneg_right mb (n 0).le]
  have r : m*E+k 7*v 5 ≤ (k 1+k 2+B)*v 1 := by
    linarith only [b,mul_pos h0 (n 0),mul_pos h3 (n 2),mul_le_mul_of_nonneg_right mb (n 1).le]
  have mh : 2*(k 1+k 2+B)*(m*v 7) ≤ k 1*(m*E) := by
    apply le_of_mul_le_mul_left _ h10
    have f := flux_ref hk hm he hv (funext hp.2)
    linarith only [mul_le_mul_of_nonneg_left (h.trans f) (show 0 ≤ 2*(k 1+k 2+B)*m by positivity),
      mul_le_mul_of_nonneg_right slow (mul_nonneg hm he.le)]
  have s : m*E+k 7*v 5 ≤ baseRate k B*v 0 := by
    unfold baseRate
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h1).mpr
    linarith only [mh,mul_le_mul_of_nonneg_left l pc.le,
      mul_le_mul_of_nonneg_left r h1.le,mul_pos h1 (mul_pos h7 (n 5))]
  refine ⟨s,?_⟩
  apply le_of_mul_le_mul_right _ (n 0)
  have f := mul_le_mul_of_nonneg_left ((le_div_iff₀' h10).mpr h) h9.le
  rw [show k 9*(k 7*v 5/k 10) = k 7*v 5*(k 9/k 10) by ring] at f
  have g : k 7*v 5 ≤ baseRate k B*v 0 := by linarith only [s,mul_nonneg hm he.le]
  linarith only [c,f,mul_nonneg hm (n 6).le,
    mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ 1+k 9/k 10)]

#print axioms base_supply

end
end GlobalEnvZ.Crossing.Net.SlowCore
