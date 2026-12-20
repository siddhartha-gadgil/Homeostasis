import LeanTheory.Design.EnvZGrowth

namespace GlobalEnvZ

noncomputable section

/-- α is the ratio CF / (B(D+F)), β = O / (N+O), τ = D/(D+F). -/
theorem drift {A B C D F I J N O k α β τ s : ℝ}
    (hx : B*α = C*(1-τ)) (hy : (N+O)*β = O) (ht : (D+F)*τ = D)
    (hs : k*β*s = A*α)
    (a z t c h y bind : ℝ) :
    (1+α)*(-A*a+B*z-k*a*y+(N+O)*h) +
    (A*a-B*z-C*z+D*t+J*c) + τ*(C*z-(D+F)*t) +
    (bind-(I+J)*c) + (1+α+β)*(k*a*y-(N+O)*h) +
    (O*h-bind+I*c) = k*β*a*(y-s) := by
  linear_combination z*hx - h*hy - t*ht + a*hs

theorem equality {a k β s y r c h total : ℝ} (ha : 0 < a) (hk : 0 < k) (hb : 0 < β)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (ht : total = r+c+y+h) (hi : total ≤ s) (hd : 0 = k*β*a*(y-s)) :
    total = s ∧ r = 0 ∧ c = 0 ∧ h = 0 := by
  have hy := (mul_eq_zero.mp hd.symm).resolve_left (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms drift
#print axioms equality
end
end GlobalEnvZ
