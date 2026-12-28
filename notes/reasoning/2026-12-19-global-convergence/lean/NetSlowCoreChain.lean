import NetSlowCoreMean
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}


def chain (k : Nine.Rates) (z : Species) :=
  (k 2*k 4*(z 0+z 7)^2+k 1*k 4*(z 0+z 7+z 1)^2+k 1*k 3*(mobile z)^2)/2

def loss3 (k : Nine.Rates) (z : Species) :=
  k 0*k 2*k 4*(z 0)^2+k 1*k 2*k 4*(z 1)^2+k 1*k 3*k 4*(z 2)^2

def response (k : Nine.Rates) (z : Species) :=
  k 1*k 4*(z 0+z 7+z 1)+k 1*k 3*mobile z

set_option maxHeartbeats 1200000 in
theorem chain_deriv (dx : HasDerivAt x (vel k m E R u v) t) (hx : x t = u-v) :
    let z := u-v
    HasDerivAt (fun s => chain k (x s))
      (response k z*(k 7*z 5)-loss3 k z-k 0*k 2*k 4*z 0*z 7-2*m*chain k z) t := by
  intro z
  let w := vel k m E R u v
  have a (i : Fin 8) := hasDerivAt_pi.mp dx i
  have b := (a 0).add (a 7)
  have c := b.add (a 1)
  have d := (((a 0).add (a 1)).add (a 2)).add (a 7)
  have e₁ : w 0+w 7 = -k 0*z 0+k 1*z 1-m*(z 0+z 7) := by
    simp [w,vel,velocity,envz_field,z]; ring
  have e₂ : w 0+w 7+w 1 = -k 2*z 1+k 3*z 2+k 7*z 5-m*(z 0+z 7+z 1) := by
    simp [w,vel,velocity,envz_field,z]; ring
  have e₃ : w 0+w 1+w 2+w 7 = -k 4*z 2+k 7*z 5-m*mobile z := by
    simp [w,vel,velocity,envz_field,z,mobile]; ring
  convert (((((b.pow 2).const_mul (k 2*k 4)).add ((c.pow 2).const_mul (k 1*k 4))).add
    ((d.pow 2).const_mul (k 1*k 3))).div_const 2) using 1
  · rfl
  simp only [Pi.add_apply]
  rw [hx,e₃,e₂,e₁]
  unfold chain response loss3 mobile
  dsimp only [z]
  ring

#print axioms chain_deriv

end
end GlobalEnvZ.Crossing.Net.SlowCore
