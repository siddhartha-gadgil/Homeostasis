import NetSlowCoreBoundaryRest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open Critical Sensor
variable {D : Set Robust.Params}
def shape (k : Nine.Rates) (d : ℝ) : Species :=
  let t := k 7/k 4
  let z := (k 3+k 4)/k 2*t
  let a := k 1/k 0*z
  let r := (k 6+k 7)/(k 5*d)
  let h := k 7/k 10
  ![a,z,t,-(a+z+t+1+h),r,1,-(r+1+h),h]

theorem formula (hk : ∀ i, 0 < k i) (he : 0 < E)
    (hx : x ∈ pool E R) (v : velocity k 0 E R x = 0) (i : Fin 8) :
    x i - corner E R i = shape k (x 3) i * x 5 := by
  have d := donor_pos hk he hx v
  have b (i) := congrFun v i
  have u := b 3
  have w := b 5
  have f := b 4
  have j := b 2
  have l := b 0
  have g := b 7
  simp [velocity,envz_field] at u w f j l g
  have aux {A B y z : ℝ} (h : 0 < A) (p : A*y = B*z) : B/A*z = y := by
    rw [div_mul_eq_mul_div,div_eq_iff h.ne',← p,mul_comm]
  have t := aux (B := k 7) (y := x 2) (z := x 5) (hk 4) (by linarith only [u,w])
  have z := aux (B := k 3+k 4) (y := x 1) (z := x 2) (hk 2) (by linarith only [j])
  have a := aux (B := k 1) (y := x 0) (z := x 1) (hk 0) (by linarith only [l,g])
  have r := aux (B := k 6+k 7) (y := x 4) (z := x 5) (mul_pos (hk 5) d) (by linarith only [w])
  have h := aux (B := k 7) (y := x 7) (z := x 5) (hk 10) (by linarith only [f,w])
  have et : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
  have rt : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
  fin_cases i <;> simp [shape,corner,add_mul,mul_assoc,t,z,a,r,h] <;> linarith only [et,rt]

theorem nonzero (hk : ∀ i, 0 < k i) {d : ℝ} (hd : 0 < d) (i : Fin 8) :
    shape k d i ≠ 0 := by
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have e := hk 3
  have f := hk 4
  have g := hk 5
  have h := hk 6
  have j := hk 7
  have l := hk 10
  fin_cases i <;> simp [shape,-div_eq_zero_iff,-mul_eq_zero,-neg_add_rev] <;> positivity

end Eight
#print axioms Eight.formula
#print axioms Eight.nonzero
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
