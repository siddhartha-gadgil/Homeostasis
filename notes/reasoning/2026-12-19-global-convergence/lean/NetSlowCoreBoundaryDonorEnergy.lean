import NetSlowCoreBoundaryTransferTest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Donor

def prim (B X q : ℝ) := B*q^2/2-X*q
def work (B X Z q : ℝ) := B*Z*q^3/3-(B+Z)*X*q^2/2+X^2*q
def adjust (B X a l v : ℝ) :=
  prim B X a*v - (B*a-X)*l*v^2/2 + B*l^2*v^3/6

def energy (m b L B X Z a l q d v : ℝ) :=
  -(d^2/2 + L*prim m X q + b*(work B X Z q + v*prim B X q - adjust B X a l v))

theorem energy_deriv {q d v : ℝ → ℝ} {u j : ℝ}
    (dq : HasDerivAt q (d s) s) (dd : HasDerivAt d u s) (dv : HasDerivAt v j s)
    (m b L B X Z a l : ℝ) :
    HasDerivAt (fun i => energy m b L B X Z a l (q i) (d i) (v i))
      (-(d s*u + L*(m*q s-X)*d s + b*((B*q s-X)*(v s+Z*q s-X)*d s +
        j*(prim B X (q s)-prim B X (a-l*v s))))) s := by
  have h (C : ℝ) := (((dq.pow 2).const_mul C).div_const 2).sub (dq.const_mul X)
  have w := ((((dq.pow 3).const_mul (B*Z)).div_const 3).sub
    (((dq.pow 2).const_mul ((B+Z)*X)).div_const 2)).add (dq.const_mul (X^2))
  have t := ((dv.const_mul (prim B X a)).sub
    (((dv.pow 2).const_mul ((B*a-X)*l)).div_const 2)).add
      (((dv.pow 3).const_mul (B*l^2)).div_const 6)
  unfold energy work adjust
  convert ((((dd.pow 2).div_const 2).add ((h m).const_mul L)).add
    (((w.add (dv.mul (h B))).sub t).const_mul b)).neg using 1
  · funext i
    simp [prim]
  norm_num [prim]
  ring

theorem gain {q d v u j r m b L B X Z a l T : ℝ}
    (ht : 0 < T) (hb : 0 < b) (hp : 0 ≤ B*q-X) (hw : 0 ≤ B*(a-l*v)-X)
    (hr : 0 ≤ r) (hm : 0 ≤ m) (e : r = v+Z*q-X+d)
    (f : u = L*(X-m*q)-(L+m)*d-b*(B*q-X+d)*r) (g : j = T*(a-l*v-q)) :
    L*d^2 ≤ -(d*u + L*(m*q-X)*d + b*((B*q-X)*(v+Z*q-X)*d +
        j*(prim B X q-prim B X (a-l*v)))) := by
  have h := mul_nonneg (mul_nonneg hb.le ht.le)
    (mul_nonneg (add_nonneg hp hw) (sq_nonneg (a-l*v-q)))
  have k := mul_nonneg (add_nonneg hm (mul_nonneg hb.le (add_nonneg hp hr))) (sq_nonneg d)
  rw [f,g]
  unfold prim
  linarith only [h,k,congrArg (fun t => b*(B*q-X)*d*t) e]

end Donor
#print axioms Donor.energy_deriv
#print axioms Donor.gain
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
