import LeanTheory.Design.EnvZGrowth

namespace GrowthStabilityDraft
set_option maxHeartbeats 800000

/-- Two inequalities for the reduced Jacobian, including zero dilution. -/
theorem bounds {A B C D F G I J L M N O m a z t p c y h : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hF : 0 < F) (hG : 0 < G) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O)
    (hm : 0 ≤ m) (ha : 0 < a)
    (e1 : L*a = (N+O+m)*h) (e2 : M*y = L*a)
    (e3 : B*z = (A+m)*a+m*h) (e4 : (D+F+m)*t = C*z)
    (e5 : J*c = (O+m)*h+m*y) (e6 : G*p = (I+J+m)*c)
    (e7 : F*t = (J+m)*c+m*p) :
    B*(D+F+m)*L*O ≤ C*F*((A+m)*(N+O+m)+m*L) ∧
    A*C*F*G*J*M ≤ B*(D+F+m)*L*(G*(J+m)+m*(I+J+m))*(M+m) := by
  let U := D+F+m
  let T := N+O+m
  let W := (A+m)*T+m*L
  let V := G*(J+m)+m*(I+J+m)
  have hz : B*z*T = W*a := by
    unfold W
    linear_combination T*e3 - m*e1
  have ht : G*F*t = V*c := by
    unfold V
    linear_combination G*e7 + m*e6
  have hc : J*c*M*T = ((O+m)*M+m*T)*L*a := by
    linear_combination M*T*e5 - (O+m)*M*e1 + m*T*e2
  have eq : C*F*W*G*J*M = B*U*L*V*((O+m)*M+m*T) := by
    apply mul_right_cancel₀ ha.ne'
    linear_combination -C*F*G*J*M*hz - B*F*G*J*M*T*e4 +
      B*U*J*M*T*ht + B*U*V*hc
  have hU : 0 < U := by unfold U; positivity
  have hT : 0 < T := by unfold T; positivity
  have hV : 0 < V := by unfold V; positivity
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < G*J*M by positivity)
    conv_rhs => rw [← mul_assoc, ← mul_assoc, eq]
    change B*U*L*O*(G*J*M) ≤ _
    have hv : G*J ≤ V := by unfold V; linarith only [mul_nonneg hG.le hm, mul_nonneg hm (show 0 ≤ I+J+m by positivity)]
    have ho : O*M ≤ (O+m)*M+m*T := by linarith only [mul_nonneg hm hM.le, mul_nonneg hm hT.le]
    calc
      _ = B*U*L*(G*J)*(O*M) := by ring
      _ ≤ _ := by gcongr
  · apply le_of_mul_le_mul_right _ hT
    change _ ≤ B*U*L*V*(M+m)*T
    have hw : A*T ≤ W := by unfold W; linarith only [mul_nonneg hm hL.le, mul_nonneg hm hT.le]
    have ho : (O+m)*M+m*T ≤ (M+m)*T := by unfold T; linarith only [mul_nonneg hN.le hM.le]
    calc
      _ = C*F*(A*T)*G*J*M := by ring
      _ ≤ C*F*W*G*J*M := by gcongr
      _ = _ := eq
      _ ≤ B*U*L*V*((M+m)*T) := by gcongr
      _ = _ := by ring

#print axioms bounds
end GrowthStabilityDraft
