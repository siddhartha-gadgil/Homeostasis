import NetSlowCoreBoundaryFive
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes

abbrev Signal := ℝ → ℂ

def wave (μ : ℂ) : Signal := fun t => Complex.exp (μ*t)

theorem osc (μ : ℂ) (t : ℝ) : HasDerivAt (wave μ) (μ * wave μ t) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
    Complex.ofRealCLM.hasDerivAt
  have e := (h.const_mul μ).cexp
  rw [mul_one,mul_comm (Complex.exp _)] at e
  exact e

theorem affine (μ a : ℂ) (f : Signal)
    (h : ∀ t, HasDerivAt f (μ*f t+a*wave μ t) t) (t : ℝ) :
    f t = (f 0+a*t)*wave μ t := by
  have one (x : ℝ) : wave μ x * wave (-μ) x = 1 := by
    simp [wave,← Complex.exp_add]
  let g : Signal := fun x => f x*wave (-μ) x-a*x
  have z (x : ℝ) : HasDerivAt g 0 x := by
    have e : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    convert ((h x).mul (osc (-μ) x)).sub (e.const_mul a) using 1
    linear_combination -a * one x
  have b := is_const_of_deriv_eq_zero (fun x => (z x).differentiableAt)
    (fun x => (z x).deriv) t 0
  simp only [g,Complex.ofReal_zero,mul_zero,sub_zero,show wave (-μ) 0 = 1 by simp [wave],mul_one] at b
  linear_combination wave μ t * b - f t * one t


def bounded (f : Signal) := ∃ M : ℝ, ∀ t, ‖f t‖ ≤ M

theorem pure {μ : ℂ} {f : Signal} (b : bounded f) (h : ∀ t, HasDerivAt f (μ*f t) t)
    (n : f 0 ≠ 0) : μ.re = 0 := by
  obtain ⟨M,m⟩ := b
  have p := norm_pos_iff.mpr n
  by_contra e
  let u := M / ‖f 0‖
  let t := u / μ.re
  have g := affine μ 0 f (by simpa using h) t
  have l := m t
  have r : μ.re*t = u := mul_div_cancel₀ _ e
  simp [g,wave,Complex.norm_exp,r] at l
  have z : ‖f 0‖*u = M := mul_div_cancel₀ _ p.ne'
  linarith only [l,z,p,mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) p.le]

theorem no_chain {μ a : ℂ} {f : Signal} (b : bounded f) (e : μ.re = 0)
    (h : ∀ t, HasDerivAt f (μ*f t+a*wave μ t) t) : a = 0 := by
  obtain ⟨M,m⟩ := b
  by_contra n
  have p := norm_pos_iff.mpr n
  let t := (M+‖f 0‖+1)/‖a‖
  have ht : 0 < t := div_pos (by linarith only [m 0,norm_nonneg (f 0)]) p
  have l := m t
  rw [affine μ a f h t,norm_mul] at l
  have w : ‖wave μ t‖ = 1 := by simp [wave,Complex.norm_exp,e]
  rw [w,mul_one] at l
  have z : ‖a*(t:ℂ)‖ = M+‖f 0‖+1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact mul_div_cancel₀ _ p.ne'
  have r := norm_sub_le (f 0+a*t) (f 0)
  rw [add_sub_cancel_left] at r
  linarith only [z,l,r]

end Modes
#print axioms Modes.no_chain
#print axioms Modes.affine
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
