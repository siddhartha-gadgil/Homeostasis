import NetSlowCoreEntropy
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

def shifted (v z : Species) := v 6+Cut.total z

def ratio (k : Nine.Rates) (v : Species) := k 8*v 0/k 10

def outputStore (k : Nine.Rates) (v z : Species) :=
  entropy (v 6) (ratio k v) (v 6+z 6) (shifted v z)

def feed (k : Nine.Rates) (v z : Species) :=
  marginal (v 6) (ratio k v) (v 6+z 6) (shifted v z)-z 7/(v 6+z 6)

set_option maxHeartbeats 1600000 in
theorem output_drift (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (ha : 0 ≤ v 0) (hp : 0 ≤ v 6)
    (hy : 0 < v 6+(u-v) 6) (hs : 0 < shifted v (u-v))
    (dx : HasDerivAt x (vel k m E R u v) t) (hx : x t = u-v) :
    let z := u-v
    ∃ d, HasDerivAt (fun r => outputStore k v (x r)) d t ∧
      d ≤ feed k v z*(k 7*z 5)+k 8*z 0*z 7-k 9/(v 6+z 6)*(z 7)^2 := by
  intro z
  let w := vel k m E R u v
  let y := v 6+z 6
  let s := shifted v z
  have sh : s-y = z 7 := by unfold s y shifted Cut.total; ring
  have rb : ratio k v*k 10 = k 8*v 0 := div_mul_cancel₀ _ (hk 10).ne'
  have pb := div_nonneg (mul_nonneg (hk 8).le ha) (hk 10).le
  have dy : HasDerivAt (fun r => v 6+x r 6) (w 6) t :=
    (hasDerivAt_pi.mp dx 6).const_add _
  have ds : HasDerivAt (fun r => shifted v (x r)) (w 6+w 7) t :=
    ((hasDerivAt_pi.mp dx 6).add (hasDerivAt_pi.mp dx 7)).const_add _
  have e := entropy_deriv (p := v 6) (b := ratio k v) dy ds (by rw [hx]; exact hy)
    (by rw [hx]; exact hs)
  rw [hx] at e
  refine ⟨_,e,?_⟩
  have out := entropy_flux (b := ratio k v) (s := s) (y := y) (a := k 8*z 0)
    (j := k 7*z 5) (N := k 9) hy hs hp pb hm (hk 10).le
  have de : k 7*z 5+k 9*(s-y)-ratio k v*k 10*(y-v 6)-k 8*z 0*y-m*(y-v 6) = w 6 := by
    rw [sh,rb]
    simp [y,z,w,vel,velocity,envz_field]
    ring
  have du : k 7*z 5-k 10*(s-y)-m*(s-v 6) = w 6+w 7 := by
    rw [sh]
    simp [s,shifted,Cut.total,z,w,vel,velocity,envz_field]
    ring
  rw [de,du,sh] at out
  change marginal (v 6) (ratio k v) y s*(w 6+w 7)-(s-y)/y*w 6 ≤ _
  rw [sh]
  exact out

#print axioms output_drift

end
end GlobalEnvZ.Crossing.Net.SlowCore
