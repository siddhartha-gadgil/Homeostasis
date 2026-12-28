import NetSlowCoreFluxC
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}
variable {B V β : ℝ}
variable {A K : ℝ}

def Signs (k : Nine.Rates) (m E R b g d β : ℝ) (S : Set Species) :=
  ∀ x ∈ S, ∀ p ∈ S,
    let v := corrected k b g d β x - corrected k b g d β p
    let c := x 5 - p 5
    distance x p ≤ 2*(|v|+|c|) ∧
    (0 ≤ v → vdot k m E R b g d β x-vdot k m E R b g d β p ≤
      k 7/4*v+crossU k m E R b g β*|c|) ∧
    (0 ≤ c → velocity k m E R x 5-velocity k m E R p 5 ≤
      -(k 7/2)*c+(k 5*(R+E)+k 7/2)*|v|)

theorem signs {s : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (pb : 0 < b) (pg : 0 < g) (pd : 0 < d)
    (pβ : 0 < β) (one : β ≤ 1)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (scale : ∀ x ∈ S, Scale k m A C H x) (proj : PlaneBound S (K*k 7))
    (ps : 0 ≤ s) (ks : K ≤ s) (ss : shiftCost A H K (b+g+d) ≤ s)
    (small : s*k 7 ≤ 1/2) (cost : ∀ x ∈ S, ∀ p ∈ S, 2*(k 5*(x 4+p 3))*s ≤ 1/2)
    (err : errorCost A C H K (b+g+d) (k 10)*k 7 ≤ 1/8) :
    Signs k m E R b g d β S := by
  intro x hx p hp v c
  have l := proj x hx p hp
  have a := shift_change hk pb pg pd (hs.nonneg x hx) (hs.nonneg p hp) (scale x hx) (scale p hp) l pβ one
  have n : 0 ≤ distance x p := by unfold distance; positivity
  have w : |v-(Cut.total x-Cut.total p)| ≤ s*k 7*distance x p :=
    a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ss (hk 7).le) n)
  have z := w.trans (mul_le_mul_of_nonneg_right small n)
  refine ⟨(compare_plane (le_refl (1/2:ℝ)) z).1,?_,?_⟩
  · intro h
    refine flux_u hk he hm hs hx hp pb pg pβ hd hg hb be z ?_ (sub_nonneg.mp h)
    rw [abs_mul,abs_of_pos pβ]
    apply (mul_le_of_le_one_left (abs_nonneg _) one).trans
    apply (rem_change hk pb pg pd (hs.nonneg x hx) (hs.nonneg p hp) (scale x hx) (scale p hp) l hm).trans
    linarith only [mul_le_mul_of_nonneg_right err (mul_nonneg (hk 7).le n)]
  intro h
  exact flux_c hk he hr hm hs hx hp ps w (l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ks (hk 7).le) n)) small (cost x hx p hp) (sub_nonneg.mp h)

#print axioms signs
end SlowCore
end
end GlobalEnvZ.Crossing.Net
