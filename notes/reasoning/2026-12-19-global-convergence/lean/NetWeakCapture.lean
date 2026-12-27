import NetLowSensorKinetic
import LeanTheory.Design.EnvZScarceSensor
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace WeakCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def stock (b g d f l : ℝ) (x : Species) :=
  (b+g+d)*x 0+(b+g)*x 1+b*x 2+(b+g+l)*x 5+(b+g+d+f)*x 7

set_option maxHeartbeats 2000000 in
theorem balance {I : ℝ} (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*R*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hl : k 7*l=1) :
    stock b g d f l (velocity k m E I x) =
    (b+g)*m*E+(b+g+l)*k 5*x 3*x 4 -
    (x 0+x 1+x 2+x 5+x 7) - k 8*f*x 0*(R-x 6) -
    k 6*(b+g+l)*x 5-m*stock b g d f l x := by
  simp [stock,velocity,envz_field]
  linear_combination -x 0*hd -x 1*hg -x 2*hb -x 7*hf -x 5*hl

theorem maximum (hs : Core k m E R S) (hx : x ∈ S) (b g d f l : ℝ) :
    ∃ z ∈ S, stock b g d f l x ≤ stock b g d f l z ∧
      stock b g d f l (velocity k m E R z) = 0 := by
  have cont : Continuous (stock b g d f l) := by unfold stock; fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  refine ⟨z,hz,mx hx,?_⟩
  have loc : IsLocalMax (fun t => stock b g d f l (w t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mx (cl t)
  have v := dw 0
  rw [hw] at v
  have a (i : Fin 8) := hasDerivAt_pi.mp v i
  exact loc.hasDerivAt_eq_zero ((((((a 0).const_mul (b+g+d)).add
    ((a 1).const_mul (b+g))).add ((a 2).const_mul b)).add
    ((a 5).const_mul (b+g+l))).add ((a 7).const_mul (b+g+d+f)))

#print axioms balance
#print axioms maximum
end WeakCapture
end
end GlobalEnvZ.Crossing.Net
