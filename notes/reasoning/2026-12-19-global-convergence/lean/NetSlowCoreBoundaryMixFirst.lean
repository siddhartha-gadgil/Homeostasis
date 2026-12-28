import NetSlowCoreBoundaryMix
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Mixed
variable {α y : ℝ}

theorem first (hk : ∀ i, 0 < k i) (ha : 0 ≤ α) (hb : α ≤ 1)
    (u : Support k m E R S) (flat : ∀ x ∈ S, read α x = y)
    {a h z : Species} (sa : a ∈ S) (sh : h ∈ S)
    (ma : s*X α h ≤ s*X α a) (mh : s*a 7 ≤ s*h 7) (mz : s*Z α a ≤ s*Z α z)
    (da : s*X α (velocity k m E R a) = 0) (dh : s*velocity k m E R h 7 = 0) :
    (k 0+k 1+m)*(s*X α a) ≤ k 1*(s*Z α z) + (α*k 0-(1-α)*m)*(s*h 7) := by
  have l := mul_le_mul_of_nonneg_left mh ha
  have aa : s*h 0 ≤ s*a 0 := by unfold X at ma; linarith only [ma,l]
  have yy : s*h 6 ≤ s*a 6 := by
    have e := congrArg (fun r => s*r) ((flat a sa).trans (flat h sh).symm)
    unfold read at e
    linarith only [e,l]
  have f : s*(k 8*h 0*h 6) ≤ s*(k 8*a 0*a 6) := by
    linarith only [mul_le_mul_of_nonneg_left aa (mul_nonneg (hk 8).le (u.nn _ sh 6)),
      mul_le_mul_of_nonneg_left yy (mul_nonneg (hk 8).le (u.nn _ sa 0))]
  have g := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hb)
  have r := mul_le_mul_of_nonneg_left mh
    (add_nonneg (mul_nonneg ha (hk 0).le)
      (mul_nonneg (sub_nonneg.mpr hb) (add_pos (hk 9) (hk 10)).le))
  simp [X,Z,velocity,envz_field,-mul_eq_zero] at da dh mz ⊢
  linarith only [da,congrArg (fun v => (1-α)*v) dh,g,r,mul_le_mul_of_nonneg_left mz (hk 1).le]

end Mixed
#print axioms Mixed.first
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
