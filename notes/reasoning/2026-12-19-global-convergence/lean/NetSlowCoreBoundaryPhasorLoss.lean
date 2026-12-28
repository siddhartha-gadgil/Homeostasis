import NetSlowCoreBoundaryPhasor
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Phasor
variable {s u v : ℂ} {A B C D F J O : ℝ}
variable {k : Nine.Rates} {a z t p r c y h : ℂ}

theorem upper (hk : ∀ i, 0 < k i) (rs : 0 ≤ s.re) (i : s.im ≠ 0)
    (b : Balance k s a z t p r c y h) (ay : a*y = 0) :
    ‖G k s*z‖ ≤ ‖(k 7:ℂ)*c‖ := by
  have e := reduced hk rs b
  have sec := (passive hk rs).2
  rcases mul_eq_zero.mp ay with ha|hy
  · rw [ha,mul_zero,zero_add] at e
    rw [← e,norm_mul,norm_mul]
    have u : sector s (k 1) := by simp [sector,(hk 1).le]
    exact mul_le_mul_of_nonneg_right (u.bound i sec) (norm_nonneg _)
  let A : ℂ := k 0
  let O : ℂ := k 10
  let U := (k 1:ℂ)*(s/(s+A))
  have l : sector s U := by
    have t := (ratio rs (hk 0) (le_refl (0:ℝ)) (hk 0).le).scale (hk 1)
    simpa [U,A] using t
  have j : (s+O)*h = (k 7:ℂ)*c := by
    unfold O
    linear_combination b.accept + s*b.total - s*hy
  have n : s+A ≠ 0 := right rs (hk 0)
  have nu : (s+A)*U = k 1*s := by unfold U; field_simp
  have id : (s+A)*(s+O)*((U+G k s)*z) = (s*(s+O)+A*O)*(k 7*c) := by
    unfold A at *
    linear_combination (s+↑(k 0))*(s+O)*e - ↑(k 0)*(s+O)*b.first -
      ↑(k 0)*s*j + (s+O)*z*nu
  apply le_trans (b := ‖(U+G k s)*z‖)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (l.bound i sec) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (mul_ne_zero n (right rs (hk 10))))
  rw [← norm_mul,id,norm_mul]
  exact mul_le_mul_of_nonneg_right (feedback rs (hk 0) (hk 10)) (norm_nonneg _)

theorem no_donor (hk : ∀ i, 0 < k i) (rs : 0 ≤ s.re) (i : s.im ≠ 0)
    (b : Balance k s a z t p r c y h) (ay : a*y = 0) (hp : p = 0) : c = 0 := by
  by_contra n
  have l : ‖(s+k 7)*c‖ ≤ ‖(k 7:ℂ)*c‖ := by
    have d := b.donor
    rw [hp,mul_zero,zero_add] at d
    rw [← d]
    apply le_trans _ (upper hk rs i b ay)
    apply le_trans (b := ‖branch k s*z‖)
    · rw [branch_eq hk rs b,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (strict rs i (hk 4)).le (norm_nonneg _)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (sector.bound i ⟨rs,mul_self_nonneg _⟩
      (passive hk rs).1) (norm_nonneg _)
  rw [norm_mul,norm_mul] at l
  exact (mul_lt_mul_of_pos_right (strict rs i (hk 7)) (norm_pos_iff.mpr n)).not_ge l

end Phasor
#print axioms Phasor.no_donor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
