import NetWeakCaptureUniform
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def sg (a : ℝ) := if a < 0 then (-1:ℝ) else 1

theorem hit (a : ℝ) : sg a*a = |a| := by
  unfold sg
  split
  · simp [abs_of_neg (by assumption : a < 0)]
  · simp [abs_of_nonneg (by linarith : 0 ≤ a)]

theorem under (a b : ℝ) : sg a*b ≤ |b| := by
  unfold sg
  split
  · simpa using neg_le_abs b
  · simpa using le_abs_self b

def sum (b g d f l : ℝ) (x : Species) :=
  (b+g+d)*x 0+(b+g)*x 1+b*x 2+l*x 5+(b+g+d+f+1)*x 6+f*x 7

def normW (b g d f l : ℝ) (x : Species) := sum b g d f l (fun i => |x i|)
def face (b g d f l : ℝ) (x v : Species) := sum b g d f l (fun i => sg (x i)*v i)

theorem below (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (x v : Species) : face b g d f l x v ≤ normW b g d f l v := by
  unfold face normW sum
  gcongr <;> apply under

theorem maximum (hs : Core k m E R S) (hx : x ∈ S) (p : Species)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l) :
    ∃ z ∈ S, normW b g d f l (x-p) ≤ normW b g d f l (z-p) ∧
      face b g d f l (z-p) (velocity k m E R z) = 0 := by
  have cont : Continuous (fun z => normW b g d f l (z-p)) := by unfold normW sum; fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  refine ⟨z,hz,mx hx,?_⟩
  have loc : IsLocalMax (fun t => face b g d f l (z-p) (w t-p)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw,show face b g d f l (z-p) (z-p) = normW b g d f l (z-p) by simp [face,normW,sum,hit]]
    exact (below pb pg pd pf pl _ _).trans (mx (cl t))
  have v := (dw 0).sub_const p
  rw [hw] at v
  have a (i : Fin 8) := (hasDerivAt_pi.mp v i).const_mul (sg ((z-p) i))
  exact loc.hasDerivAt_eq_zero (((((((a 0).const_mul (b+g+d)).add
    ((a 1).const_mul (b+g))).add ((a 2).const_mul b)).add
    ((a 5).const_mul l)).add ((a 6).const_mul (b+g+d+f+1))).add ((a 7).const_mul f))

#print axioms maximum
end AllCapture
end
end GlobalEnvZ.Crossing.Net
