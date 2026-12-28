import NetSlowCoreStockExample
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

theorem reference_bounds (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hv : v ∈ pool E R)
    (eq : velocity k m E R v = 0) (pj : 0 < k 7*v 5)
    (one : m ≤ 1) (slow : 2*k 2*m ≤ k 1*k 10) :
    k 1*(k 7*v 5) ≤ (2*(k 0+1)*k 2)*v 0 ∧ k 8*v 6 ≤ (2*(k 0+1)*k 2)/k 1*(1+k 9/k 10) := by
  have n : ∀ i, 0 ≤ v i := hv.1
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have tot : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have f (i : Fin 8) : velocity k m E R v i = 0 := by rw [eq]; rfl
  have a := f 0
  have b := f 1
  have c := f 6
  have d := f 7
  simp [velocity,envz_field] at a b c d
  have h : k 10*v 7 ≤ k 7*v 5 := by
    linarith only [c,d,mul_nonneg hm (n 6),mul_nonneg hm (n 7)]
  have l : k 1*v 1 ≤ (k 0+1)*v 0+m*v 7 := by
    linarith only [a,d,mul_le_mul_of_nonneg_right one (n 0)]
  have r : k 7*v 5 ≤ k 2*v 1 := by
    linarith only [a,b,d,mul_nonneg h3.le (n 2),mul_nonneg hm
      (show 0 ≤ E-v 0-v 7-v 1 by linarith only [tot,n 2,n 3,n 5])]
  have p : k 1*(k 7*v 5) ≤ (2*(k 0+1)*k 2)*v 0 := by
    linarith only [mul_le_mul_of_nonneg_right slow (n 7),mul_le_mul_of_nonneg_left h h1.le,
      mul_le_mul_of_nonneg_left l h2.le,mul_le_mul_of_nonneg_left r h1.le]
  refine ⟨p,?_⟩
  have g : k 8*v 6*v 0 ≤ (k 7*v 5)*(1+k 9/k 10) := by
    have f := mul_le_mul_of_nonneg_left ((le_div_iff₀' h10).mpr h) h9.le
    rw [show k 9*(k 7*v 5/k 10) = k 7*v 5*(k 9/k 10) by ring] at f
    linarith only [c,f,mul_nonneg hm (n 6)]
  apply le_of_mul_le_mul_left _ (mul_pos h1 pj)
  have e : k 1*((2*(k 0+1)*k 2)/k 1) = (2*(k 0+1)*k 2) := mul_div_cancel₀ _ h1.ne'
  linarith only [mul_le_mul_of_nonneg_right p (mul_nonneg h8.le (n 6)),
    mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2*(k 0+1)*k 2),
    congrArg (fun q => q*(k 7*v 5)*(1+k 9/k 10)) e]

#print axioms reference_bounds

end
end GlobalEnvZ.Crossing.Net.SlowCore
