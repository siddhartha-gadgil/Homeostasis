import NetSlowCoreMeanStock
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

def refCap (k : Nine.Rates) (M : ℝ) :=
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  (b+g)*M+(b+g+f)*M+(2*(k 0+1)*k 2)/k 1*(1+k 9/k 10)

def capBound (k : Nine.Rates) (M : ℝ) :=
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  (f*(k 8*Growth.Y k)+(b+g+d+f+f*Cut.factor k)*
    ((b+g)*M+(b+g+f)*(M+refCap k M)))/min b f

set_option maxHeartbeats 1600000 in
theorem scaled_stock (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (pj : 0 < k 7*v 5) (one : m ≤ 1) (slow : 2*k 2*m ≤ k 1*k 10)
    (small : k 7 ≤ 1) (syn : k 8*(m*E) ≤ M) (flow : k 8*(k 7*v 5) ≤ M) :
    k 8*stock v ≤ refCap k M ∧ k 8*stockCap k m E v ≤ capBound k M := by
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h10 := hk 10
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have hf : (k 9+k 10)*f-k 9*f=1 := by unfold f; field_simp; ring
  have hd : k 0*d=1+k 8*0*(f-f) := by unfold d; field_simp; ring
  have hg : k 2*g=1+k 1*d := by unfold g; field_simp
  have hb : k 4*b=1+k 3*g := by unfold b; field_simp
  have h8 := hk 8
  have p : ∀ i, 0 ≤ v i := hv.1
  have h := balance (k := k) (m := m) (E := E) (R := R) (x := v) hf hd hg hb
  rw [eq] at h
  have n : 0 ≤ loadX b g d f f v := add_nonneg
    ((mul_nonneg (add_pos (add_pos pb pg) pd).le (p 0)).trans (mobile_bounds pb pg pd pf p).1)
    (mul_nonneg pf.le (p 6))
  rw [show loadX b g d f f 0 = 0 by simp [loadX,read] ] at h
  simp only [sub_self,zero_mul,mul_zero,sub_zero] at h
  have mob : mobile v ≤ (b+g)*m*E+(b+g+f)*(k 7*v 5) := by
    linarith only [h,mul_nonneg hm n]
  have y := (reference_bounds hk hm hv eq pj one slow).2
  have st : k 8*stock v ≤ refCap k M := by
    unfold stock refCap
    dsimp only
    linarith only [y,mul_le_mul_of_nonneg_left mob h8.le,
      mul_le_mul_of_nonneg_left syn (add_pos pb pg).le,
      mul_le_mul_of_nonneg_left flow (add_pos (add_pos pb pg) pf).le]
  have stp : 0 ≤ stock v := by
    unfold stock mobile
    linarith only [p 0,p 1,p 2,p 7,p 6]
  have j : k 8*(k 7*(v 5+stock v)) ≤ M+refCap k M := by
    linarith only [flow,st,mul_le_mul_of_nonneg_left small (mul_nonneg h8.le stp)]
  refine ⟨st,?_⟩
  have pfac := Cut.factor_pos hk
  have pa : 0 < b+g+d+f+f*Cut.factor k := by positivity
  unfold stockCap capBound
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (lt_min pb pf).le
  linarith only [mul_le_mul_of_nonneg_left syn (mul_pos pa (add_pos pb pg)).le,
    mul_le_mul_of_nonneg_left j (mul_pos pa (add_pos (add_pos pb pg) pf)).le]

#print axioms scaled_stock

end
end GlobalEnvZ.Crossing.Net.SlowCore
