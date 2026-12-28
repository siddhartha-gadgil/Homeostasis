import NetSlowCoreBoundaryNormalize
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable (q : Model k E R (region m E R))
variable (hm : 0 ≤ m) (h : Edge k m E R p S)

def height (u : Pair) (t : ℝ) :=
  Real.log (size (strip (velocity k m E R (q.move t u.1)) (q.push t u.1 u.2))) / 2

theorem eval_growth {u : Pair} (hu : valid k m E R S u) (t : ℝ) :
    growth k m E R S (path q hm h hu t) =
      rate (fderiv ℝ (velocity k m E R) (q.move t u.1))
        (strip (velocity k m E R (q.move t u.1)) (q.push t u.1 u.2)) := by
  simp only [growth,path,normalize,raw,Transverse.unit]
  have d := nz (carry q hm h hu t).2
  simp only [raw] at d
  exact scaled_rate _ _ (inv_ne_zero (norm_ne_zero_iff.mpr d))


theorem height_rate {u : Pair} (hu : valid k m E R S u) (t : ℝ) :
    HasDerivAt (height q u) (growth k m E R S (path q hm h hu t)) t := by
  let y := fun r => q.move r u.1
  let F := velocity k m E R
  let J := fderiv ℝ F (y t)
  let w := fun r => q.push r u.1 u.2
  have a := physical q hm h.minimal.1 hu.1 t
  have d : HasDerivAt (F ∘ y) (J (F (y t))) t :=
    ((smooth_velocity k m E R).differentiable (by norm_num) (y t)).hasFDerivAt.comp_hasDerivAt t a.2
  have e : HasDerivAt w (J (w t)) t := push_rate q hm h.minimal.1 hu.1 t u.2
  have n : strip (F (y t)) (w t) ≠ 0 := by
    simpa only [raw] using nz (carry q hm h hu t).2
  rw [eval_growth]
  exact log_rate (F := F ∘ y) (w := w) (J := J) (t := t) (h.nonzero _ a.1) d e n

end Rim
#print axioms Rim.height_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
