import NetSlowCoreBoundaryDonorEnergy
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Donor
def q (k : Nine.Rates) (x : Species) := (x 3+x 5)/k 7
def v (k : Nine.Rates) (x : Species) :=
  x 4+x 5+(k 10*(k 7/k 0)-k 7)*q k x
def d (k : Nine.Rates) (m X : ℝ) (x : Species) := X-x 5-m*q k x

variable {X : ℝ}

theorem q_deriv {z : ℝ → Species} (hk : ∀ i, 0 < k i)
    (dz : HasDerivAt z (velocity k m E R (z s)) s) (t : k 4*z s 2/k 7 = X) :
    HasDerivAt (fun i => q k (z i)) (d k m X (z s)) s := by
  have h := hasDerivAt_pi.mp dz
  unfold q d
  convert ((h 3).add (h 5)).div_const (k 7) using 1
  rw [← t]
  simp [velocity,envz_field,q]
  have := hk 7
  field_simp
  ring

theorem d_deriv {z : ℝ → Species} (hk : ∀ i, 0 < k i)
    (dz : HasDerivAt z (velocity k m E R (z s)) s) (t : k 4*z s 2/k 7 = X) :
    let L := k 6+k 7+m
    HasDerivAt (fun i => d k m X (z i))
      (L*(X-m*q k (z s))-(L+m)*d k m X (z s)-
        k 5*((k 7+m)*q k (z s)-X+d k m X (z s))*z s 4) s := by
  intro L
  have h := q_deriv hk dz t
  convert ((hasDerivAt_pi.mp dz 5).const_sub X).sub (h.const_mul m) using 1
  · funext i; rfl
  simp [velocity,envz_field,L,d,q]
  have := hk 7
  field_simp
  ring

def level (k : Nine.Rates) (m E R X Z W : ℝ) :=
  (k 10*(E-Z-W-((k 1+k 2+m)*Z-k 3*W-m*E)/k 0)+m*R+
    (k 10*(k 7/k 0)-k 7)*X)/(k 10*k 7)

theorem v_deriv {z : ℝ → Species} (hk : ∀ i, 0 < k i)
    (dz : HasDerivAt z (velocity k m E R (z s)) s) (t : k 4*z s 2/k 7 = X)
    (tot : envzCons (z s) = ![E,R]) (stop : velocity k m E R (z s) 1 = 0) :
    HasDerivAt (fun i => v k (z i)) (k 10*k 7*(level k m E R X (z s 1) (z s 2) -
      m/(k 10*k 7)*v k (z s)-q k (z s))) s := by
  have h := hasDerivAt_pi.mp dz
  convert ((h 4).add (h 5)).add ((q_deriv hk dz t).const_mul (k 10*(k 7/k 0)-k 7)) using 1
  · funext i; rfl
  have a := congrFun tot 0
  simp [envzCons] at a
  simp [velocity,envz_field] at stop
  have h₀ := hk 0
  have h₇ := hk 7
  have h₁₀ := hk 10
  simp [velocity,envz_field,level,v,q,d]
  field_simp
  grind

end Donor
#print axioms Donor.q_deriv
#print axioms Donor.d_deriv
#print axioms Donor.v_deriv
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
