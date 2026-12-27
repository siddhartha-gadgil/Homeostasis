import NetSlowCorePlaneForces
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

def plane (x : Species) := (Cut.total x,x 5)

def PlaneBound (S : Set Species) (L : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, size (x-y) ≤ L*(|Cut.total x-Cut.total y|+|x 5-y 5|)

theorem plane_bound (hs : Core k m E R S) (hm : 0 ≤ m) (pq : 0 < q)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pt : 0 < t)
    (h : ∀ x ∈ S, ∀ p ∈ S, PlaneForces k m E R b g d f t q x p) :
    PlaneBound S (t/b) := by
  intro x hx y hy
  have l := plane_projection hs hm pq pb pg pd pf h hx hy
  unfold planeGap at l
  rw [Cut.total_sub,Pi.sub_apply] at l
  have u := (sandwich pb pg pd pf (x-y)).1
  rw [div_mul_eq_mul_div,le_div_iff₀ pb,mul_comm (size _)]
  apply u.trans
  rw [← sq_le_sq₀ ((mul_nonneg pb.le (size_pos _)).trans u) (by positivity)]
  have a := mul_nonneg (sq_nonneg t) (mul_nonneg (abs_nonneg (Cut.total x-Cut.total y))
    (abs_nonneg (x 5-y 5)))
  rw [mul_pow,add_sq,sq_abs,sq_abs]
  linarith only [l,a]

set_option maxHeartbeats 1000000 in
theorem plane_coords {L : ℝ} (hs : Core k m E R S) (h : PlaneBound S L)
    (x : Species) (hx : x ∈ S) (y : Species) (hy : y ∈ S) (i : Fin 8) :
    |x i-y i| ≤ (1+L)*(|Cut.total x-Cut.total y|+|x 5-y 5|) := by
  apply le_trans _ (show |Cut.total x-Cut.total y|+size (x-y)+|x 5-y 5| ≤ _ by
    linarith only [h x hx y hy])
  have e (z : Species) (hz : z ∈ S) : z 0+z 1+z 2+z 3+z 5+z 7 = E :=
    congrFun (hs.totals z hz) 0
  have r (z : Species) (hz : z ∈ S) : z 4+z 5+z 6+z 7 = R :=
    congrFun (hs.totals z hz) 1
  have v (j : Fin 8) := abs_le.mp (le_refl |x j-y j|)
  have u := abs_le.mp (le_refl |Cut.total x-Cut.total y|)
  simp only [size,Pi.sub_apply,Cut.total] at u ⊢
  fin_cases i <;> simp <;> try positivity
  all_goals apply abs_le.mpr; constructor <;>
    linarith only [v 0,v 1,v 2,v 5,v 7,u,e x hx,e y hy,r x hx,r y hy]


theorem plane_embedding {L : ℝ} (hs : Core k m E R S) (h : PlaneBound S L) :
    Topology.IsEmbedding (fun x : S => plane x) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.compact
  have cont : Continuous (fun x : S => plane x) := (show Continuous plane by
    unfold plane Cut.total
    fun_prop).comp continuous_subtypeVal
  refine (cont.isClosedEmbedding ?_).isEmbedding
  intro x y eq
  apply Subtype.ext
  funext i
  have a := plane_coords hs h x x.property y y.property i
  have u : Cut.total x = Cut.total y := congrArg Prod.fst eq
  have c : (x : Species) 5 = (y : Species) 5 := congrArg Prod.snd eq
  rw [u,c,sub_self,sub_self,abs_zero,zero_add,mul_zero] at a
  exact sub_eq_zero.mp (abs_nonpos_iff.mp a)

#print axioms plane_bound
#print axioms plane_coords
#print axioms plane_embedding
end SlowCore
end
end GlobalEnvZ.Crossing.Net
