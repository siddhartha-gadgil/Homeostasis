import RadiiFastRatio
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem fast_family (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    {n : ℝ} (hn : 2 ≤ n) (a : k 0 = 5*n) (b : k 1 = 5*n)
    (c : k 2 = n) (d : k 3 = 4*n-1) (f : k 4 = 1) :
    Robust.good (k,1,E,R) ∧ k 3+k 4 < k 0 ∧
    1 < k 2*((k 0+k 1)/(1+k 0+k 1)) ∧
    1 < 4*delivery k 1+2*inputRate k 1*(1+k 0/k 1) := by
  have pn : 0 < n := by linarith
  have dn : k 3+k 4 = 4*n := by rw [d,f]; ring
  refine ⟨productive_unordered hk one_pos he hr ?_,by linarith,?_,?_⟩
  · rw [dn,a,b,c,f,d]
    field_simp
    nlinarith
  · rw [a,b,c]
    field_simp
    nlinarith
  · unfold delivery inputRate
    rw [a,b,c,d,f,div_self (by positivity : 5*n ≠ 0)]
    have e : n+(4*n-1)+1+1 = 5*n+1 := by ring
    have u : 4*n-1+1+1 = 4*n+1 := by ring
    rw [e,u]
    field_simp
    nlinarith

#print axioms fast_family
end
end GlobalEnvZ.Width.Radii
