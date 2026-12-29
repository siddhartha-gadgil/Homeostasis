import NetSlowCoreBoundaryWindowLowInputSupply
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

def offset (l n : ℝ) (x : Species) := x 2-l*(x 0+x 7)+n*(x 4-x 3)

theorem offset_deriv {f : ℝ → Species} {z : Species} (h : HasDerivAt f z 0) (l n : ℝ) :
    HasDerivAt (fun t => offset l n (f t)) (offset l n z) 0 := by
  have j (i) := hasDerivAt_pi.mp h i
  exact ((j 2).sub (((j 0).add (j 7)).const_mul l)).add (((j 4).sub (j 3)).const_mul n)

theorem offset_order (d : Assumptions k m E R η S v)
    (lp : 0 < a) (np : 0 < n) (id : a*(k 0+k 1+m) = k 2) (link : n*k 10 = a*k 0)
    (tx : x 0+x 1+x 2+x 3+x 5+x 7 = E) (tu : u 0+u 1+u 2+u 3+u 5+u 7 = E)
    (eq : offset a n (velocity k m E R x) = offset a n (velocity k m E R u))
    (pos : 0 ≤ L) (pool : u 3+u 5-(x 3+x 5) ≤ L)
    (gap : n*((u 4-u 3)-(x 4-x 3)) ≤ L) : x 2-u 2 ≤ L := by
  have p := mul_pos lp (add_pos_of_pos_of_nonneg (d.hk 0) d.hm)
  have q := add_pos (add_pos (d.hk 3) (d.hk 4)) (mul_pos np (d.hk 4))
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (add_pos p q) d.hm)
  simp [offset,velocity,envz_field] at eq
  linarith only [eq,congrArg (fun b => b*(x 1-u 1)) id,
    congrArg (fun b => b*(x 7-u 7)) link,congrArg (fun b => a*(k 0+m)*b) (tx.trans tu.symm),
    mul_le_mul_of_nonneg_left pool p.le,mul_le_mul_of_nonneg_left gap d.hm,mul_nonneg q.le pos]

theorem coefficients (d : Assumptions k m E R η S v) :
    ∃ a n : ℝ, 0 < a ∧ 0 < n ∧ a*(k 0+k 1+m) = k 2 ∧ n*k 10 = a*k 0 ∧ a*k 0 ≤ k 2 := by
  have r := add_pos_of_pos_of_nonneg (add_pos (d.hk 0) (d.hk 1)) d.hm
  let a := k 2/(k 0+k 1+m)
  have lp : 0 < a := div_pos (d.hk 2) r
  have id : a*(k 0+k 1+m) = k 2 := div_mul_cancel₀ _ r.ne'
  exact ⟨a,a*k 0/k 10,lp,div_pos (mul_pos lp (d.hk 0)) (d.hk 10),id,
    div_mul_cancel₀ _ (d.hk 10).ne',by linarith only [id,mul_pos lp (d.hk 1),mul_nonneg lp.le d.hm]⟩

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.offset_order
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
