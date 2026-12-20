import LeanTheory.Design.EnvZGrowth

namespace GlobalEnvZ

/-- Tested upper endpoint for the equilibrium coefficient in the paired rate family. -/
theorem polytopeMargin {D O J m : ℝ} (hD : 0 < D) (hO : 0 < O)
    (hJ : 0 < J) (hJ' : J ≤ 1) (hm : 0 ≤ m) :
    D * m + D * (1 + m) * (2 * O + m) ≤
      (2 * D + m) * (1 + m / J) * (O + m) := by
  have h : m ≤ m / J := (le_div_iff₀ hJ).mpr (by nlinarith)
  calc
    _ ≤ (2 * D + m) * (1 + m) * (O + m) := by
      have hp : 0 ≤ m * (m * D + (1 + m) * (O + m)) := by positivity
      linarith only [hp]
    _ ≤ _ := by gcongr

/-- The row used to expose the closed-system kernel in a frozen secant.
The two association differences are G*p + H*r and L*a + M*y. -/
theorem frozenDrift {A B C D F I J N O G H L M α β θ : ℝ}
    (hx : B*α = C*(1-θ)) (hy : (N+O)*β = O) (ht : (D+F)*θ = D)
    (hs : β*L = A*α) (a z t c h p r y : ℝ) :
    (1+α)*(-A*a+B*z-(L*a+M*y)+(N+O)*h) +
    (A*a-B*z-C*z+D*t+J*c) + θ*(C*z-(D+F)*t) +
    (G*p+H*r-(I+J)*c) + (1+α+β)*(L*a+M*y-(N+O)*h) +
    (O*h-(G*p+H*r)+I*c) = β*M*y := by
  linear_combination z*hx - h*hy - t*ht + a*hs

/-- After the drift forces y=0, the linear balances give positive
multiples z₀,t₀,c₀,h₀ of a. The remaining binding equation kills a. -/
theorem frozenKernel {a p r z₀ t₀ c₀ h₀ G H K : ℝ}
    (hz : 0 < z₀) (ht : 0 < t₀) (hc : 0 < c₀) (hh : 0 < h₀)
    (hG : 0 < G) (hH : 0 < H) (hK : 0 < K)
    (hp : p = -(a + z₀*a + t₀*a + c₀*a + h₀*a))
    (hr : r = -(c₀*a + h₀*a))
    (he : G*p + H*r = K*(c₀*a)) : a = 0 := by
  subst p r
  have H₀ : (G*(1+z₀+t₀+c₀+h₀) + H*(c₀+h₀) + K*c₀)*a = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp H₀).resolve_left (by positivity)

#print axioms polytopeMargin
#print axioms frozenDrift
#print axioms frozenKernel
end GlobalEnvZ
