import NetSlowCoreShiftFlux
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

variable {e h Y P U s : ℝ}



def regularStore (k : Nine.Rates) (l : ℝ) (v z : Species) :=
  entropy (v 6+l) (ratio k v) (v 6+l+z 6) (v 6+l+Cut.total z)

def regularFeed (k : Nine.Rates) (l : ℝ) (v z : Species) :=
  marginal (v 6+l) (ratio k v) (v 6+l+z 6) (v 6+l+Cut.total z)-z 7/(v 6+l+z 6)

def OutputRange (l B : ℝ) (v z : Species) :=
  v 6+l+z 6 ∈ Ioc 0 B ∧ v 6+l+Cut.total z ∈ Ioc 0 B

set_option maxHeartbeats 1500000 in
theorem regular_output (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (pl : 0 < l)
    (la : 3*l ≤ v 0) (py : 0 ≤ v 6) (nu : 0 ≤ u 0)
    (box : OutputRange l B v (u-v))
    (dx : HasDerivAt x (vel k m E R u v) t) (hx : x t = u-v) :
    let z := u-v
    ∃ d, HasDerivAt (fun r => regularStore k l v (x r)) d t ∧
      d ≤ regularFeed k l v z*(k 7*z 5)+k 8*z 0*z 7+k 8*(z 0)^2/2-
        (k 9+k 10)/B*(z 7)^2 := by
  intro z
  let w := vel k m E R u v
  let y := v 6+l+z 6
  let s := v 6+l+Cut.total z
  have sh : s-y = z 7 := by unfold s y Cut.total; ring
  have rb : ratio k v*k 10 = k 8*v 0 := div_mul_cancel₀ _ (hk 10).ne'
  have dy : HasDerivAt (fun r => v 6+l+x r 6) (w 6) t :=
    (hasDerivAt_pi.mp dx 6).const_add _
  have ds : HasDerivAt (fun r => v 6+l+Cut.total (x r)) (w 6+w 7) t :=
    ((hasDerivAt_pi.mp dx 6).add (hasDerivAt_pi.mp dx 7)).const_add _
  have e := entropy_deriv (p := v 6+l) (b := ratio k v) dy ds
    (by rw [hx]; exact box.1.1) (by rw [hx]; exact box.2.1)
  rw [hx] at e
  refine ⟨_,e,?_⟩
  have nx : 0 ≤ v 0+z 0 := by simpa [z] using nu
  have out := shift_flux (s := s) (y := y) (j := k 7*z 5) box.1.1 box.2.1
    box.1.2 box.2.2 pl (le_add_of_nonneg_left py) la nx hm (hk 10) (hk 8) (hk 9).le rb
  have de : k 7*z 5+k 9*(s-y)-k 8*v 0*(y-(v 6+l))-k 8*z 0*(y-l)-m*(y-(v 6+l)) = w 6 := by
    rw [sh]
    simp [y,z,w,vel,velocity,envz_field]
    ring
  have du : k 7*z 5-k 10*(s-y)-m*(s-(v 6+l)) = w 6+w 7 := by
    rw [sh]
    simp [s,Cut.total,z,w,vel,velocity,envz_field]
    ring
  rw [de,du,sh] at out
  change marginal (v 6+l) (ratio k v) y s*(w 6+w 7)-(s-y)/y*w 6 ≤ _
  rw [sh]
  exact out

#print axioms regular_output

end
end GlobalEnvZ.Crossing.Net.SlowCore
