import NetSlowCoreBoundaryTriBound
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
def cum (k : Nine.Rates) (x : Species) : Vec :=
  ![k 10*(x 0+x 7), k 10*(x 0+x 7+x 1), k 10*(x 0+x 7+x 1+x 2)]

def diag (k : Nine.Rates) : Vec :=
  ![1/k 0,k 1/k 0/k 2,k 1/k 0*k 3/k 2/k 4]

def source (k : Nine.Rates) (m E R c : ℝ) : Vec :=
  ![(k 7+m)*c-m*R,diag k 1*k 10*(m*E+k 7*c),diag k 2*k 10*(m*E+k 7*c)]

theorem cum_deriv {z : ℝ → Species} (k : Nine.Rates) (dz : HasDerivAt z x s) :
    HasDerivAt (fun i => cum k (z i)) (cum k x) s := by
  have h := hasDerivAt_pi.mp dz
  have a := (h 0).add (h 7)
  have j := a.add (h 1)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact a.const_mul (k 10)
  · exact j.const_mul (k 10)
  · exact (j.add (h 2)).const_mul (k 10)

theorem sensor_eq {c : ℝ} (hk : ∀ i, 0 < k i) (hc : x 5 = c)
    (dc : velocity k m E R x 5 = 0) :
    let v := cum k x
    let d := velocity k m E R x 4
    k 10*x 0 = v 0-d-m*x 4-((k 7+m)*c-m*R) ∧
    diag k*cum k (velocity k m E R x) =
      pin (d+m*x 4)-act (k 1/k 0) (k 1/k 0*k 3/k 2) v-m • (diag k*v)+source k m E R c := by
  intro v d
  have e : d = k 10*x 7-m*x 4-((k 7+m)*c-m*R) := by
    subst c
    unfold d
    simp [velocity,envz_field] at dc ⊢
    linarith only [dc]
  rw [e]
  constructor
  · simp [v,cum]
    ring
  have a := hk 0
  have b := hk 2
  have j := hk 4
  funext i
  fin_cases i <;> simp [v,cum,act,diag,source,pin,Matrix.vecHead,Matrix.vecTail,
    velocity,envz_field,hc] <;> field_simp <;> ring

end Transfer
#print axioms Transfer.sensor_eq
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
