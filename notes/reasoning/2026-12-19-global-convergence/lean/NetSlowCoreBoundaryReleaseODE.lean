import NetSlowCoreBoundaryRelease
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
variable {c : ℝ}

def baseline (k : Nine.Rates) (m c : ℝ) (x : Species) :=
  ((k 10+m)/k 10)*(x 6+x 7) - k 7*c/k 10

def V (k : Nine.Rates) (m c : ℝ) (x : Species) :=
  loss (k 10) (k 10+m) (k 9) (k 7*c) m (x 4) (x 6) (baseline k m c x)

theorem balance (hc : x 5 = c) (dc : velocity k m E R x 5 = 0)
    (t : x 4+x 5+x 6+x 7 = R) :
    velocity k m E R x 4 = (k 10+m)*x 7+m*x 6-k 7*c := by
  subst c
  simp [velocity,envz_field] at dc ⊢
  linarith only [dc,congrArg (fun a => m*a) t]

theorem offset (hk : ∀ i, 0 < k i) (hc : x 5 = c) (dc : velocity k m E R x 5 = 0)
    (t : x 4+x 5+x 6+x 7 = R) :
    velocity k m E R x 4 = k 10*(baseline k m c x-x 6) := by
  rw [balance hc dc t]
  unfold baseline
  have := hk 10
  field_simp
  ring

theorem V_deriv {z : ℝ → Species} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (dz : HasDerivAt z (velocity k m E R (z s)) s)
    (hc : z s 5 = c) (dc : velocity k m E R (z s) 5 = 0)
    (t : z s 4+z s 5+z s 6+z s 7 = R) (pc : 0 ≤ c)
    (hy : 0 < z s 6) (hz : 0 < baseline k m c (z s)) :
    ∃ v, HasDerivAt (fun i => V k m c (z i)) v s ∧
      v ≤ k 8*z s 0*velocity k m E R (z s) 4 -
        k 9*(velocity k m E R (z s) 4)^2/((k 10+m)*z s 6) := by
  have d := hasDerivAt_pi.mp dz
  have b := balance hc dc t
  have a : HasDerivAt (fun i => baseline k m c (z i))
      (-((k 10+m)/k 10)*velocity k m E R (z s) 4) s := by
    unfold baseline
    convert (((d 6).add (d 7)).const_mul ((k 10+m)/k 10)).sub_const (k 7*c/k 10) using 1
    rw [b]
    simp [velocity,envz_field,hc]
    ring
  have hb := add_pos_of_pos_of_nonneg (hk 10) hm
  refine ⟨_,loss_deriv (d 4) (d 6) a (hk 10) hb hy hz (k 9) (k 7*c) m,?_⟩
  apply loss_gap (hk 10) hb (hk 9) (mul_nonneg (hk 7).le pc) hy hz (offset hk hc dc t) b
  simp [velocity,envz_field,hc]
  ring

end Transfer
#print axioms Transfer.V_deriv
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
