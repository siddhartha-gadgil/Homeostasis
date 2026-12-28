import NetSlowCoreBoundaryReactantFlat
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}
namespace Path
variable (g : Path k m E R z)
include g
variable {b : ℝ}

theorem rel₁ (f : ∀ t, z t 0 = b) (t : ℝ) :
    let w := velocity k m E R (z t)
    k 1*w 1-k 8*b*w 6+(k 9+k 10)*w 7 = 0 := by
  have e : (fun i => k 1*z i 1-k 8*b*z i 6+(k 9+k 10)*z i 7) = fun _ => (k 0+m)*b := by
    funext i
    have h := g.stop f i
    simp [velocity,envz_field,f] at h
    linarith only [h]
  have h := hasDerivAt_pi.mp (g.diff t)
  have d := (((h 1).const_mul (k 1)).sub ((h 6).const_mul (k 8*b))).add
    ((h 7).const_mul (k 9+k 10))
  exact d.unique (show HasDerivAt (fun i => k 1*z i 1-k 8*b*z i 6+(k 9+k 10)*z i 7) 0 t by
    rw [e]; exact hasDerivAt_const _ _)

theorem rel₂ (f : ∀ t, z t 0 = b) (l : k 1 = k 8*b) (t : ℝ) :
    let w := velocity k m E R (z t)
    (k 9+k 10-k 2)*w 1+k 3*w 2+k 10*w 7 = 0 := by
  have e : (fun i => (k 9+k 10-k 2)*z i 1+k 3*z i 2+k 10*z i 7) =
      fun _ => ((k 1+k 9+k 10+m)*(k 0+m)*b-k 1*(k 0*b+m*E))/k 1 := by
    funext i
    apply (eq_div_iff (g.rates 1).ne').mpr
    have h := g.stop f i
    have j := g.rel₁ f i
    simp [velocity,envz_field,f,← l] at h j
    linear_combination j + (k 1+k 9+k 10+m)*h
  have h := hasDerivAt_pi.mp (g.diff t)
  have d := (((h 1).const_mul (k 9+k 10-k 2)).add ((h 2).const_mul (k 3))).add
    ((h 7).const_mul (k 10))
  exact d.unique (show HasDerivAt (fun i => (k 9+k 10-k 2)*z i 1+k 3*z i 2+k 10*z i 7) 0 t by
    rw [e]; exact hasDerivAt_const _ _)

theorem rel₃ (f : ∀ t, z t 0 = b) (l : k 1 = k 8*b) (u : k 9+k 10-k 2 = 0) (t : ℝ) :
    let w := velocity k m E R (z t)
    (k 3*k 2+k 10*k 1)*w 1-k 3*(k 3+k 4+m)*w 2-k 10*m*w 7 = 0 := by
  have e : (fun i => (k 3*k 2+k 10*k 1)*z i 1-k 3*(k 3+k 4+m)*z i 2-k 10*m*z i 7) =
      fun _ => k 10*(k 0+m)*b := by
    funext i
    have h := g.stop f i
    have j := g.rel₂ f l i
    simp [velocity,envz_field,f,u] at h j
    linear_combination j + k 10*h
  have h := hasDerivAt_pi.mp (g.diff t)
  have d := (((h 1).const_mul (k 3*k 2+k 10*k 1)).sub
    ((h 2).const_mul (k 3*(k 3+k 4+m)))).sub ((h 7).const_mul (k 10*m))
  exact d.unique (show HasDerivAt (fun i =>
    (k 3*k 2+k 10*k 1)*z i 1-k 3*(k 3+k 4+m)*z i 2-k 10*m*z i 7) 0 t by
    rw [e]; exact hasDerivAt_const _ _)

end Path
end Modes
#print axioms Modes.Path.rel₃
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
