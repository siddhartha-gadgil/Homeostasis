import NetSlowCoreBoundaryCarry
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

theorem generic_cont (F : Species → Species) (cv : Continuous F) (u : Pair)
    (hf : F u.1 ≠ 0) (hv : strip (F u.1) u.2 ≠ 0) :
    ContinuousAt (fun v : Pair => (v.1,Transverse.unit (F v.1) v.2)) u := by
  have a : Continuous (fun v : Pair => ∑ i, F v.1 i * v.2 i) := by
    apply continuous_finsetSum; intro i _; fun_prop
  have b : Continuous (fun v : Pair => ∑ i, F v.1 i ^ 2) := by
    apply continuous_finsetSum; intro i _; fun_prop
  have d : ContinuousAt (fun v : Pair => Transverse.coeff (F v.1) v.2) u :=
    a.continuousAt.div b.continuousAt (size_pos hf).ne'
  have e : ContinuousAt (fun v : Pair => strip (F v.1) v.2) u :=
    continuousAt_snd.sub (d.smul (cv.comp continuous_fst).continuousAt)
  exact (continuousAt_fst (p := u)).prodMk ((e.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul e)

include h in
theorem normal_cont {u : Pair} (hu : valid k m E R S u) :
    ContinuousAt (normalize k m E R) u :=
  generic_cont _ (smooth_velocity k m E R).continuous u (h.nonzero _ hu.1) (nz hu.2)

set_option maxHeartbeats 800000 in
theorem raw_cont : Continuous (Function.uncurry (raw q)) := by
  have a : Continuous (fun v : ℝ × Pair => q.move v.1 v.2.1) :=
    q.move_regular.continuous.comp (f := fun v : ℝ × Pair => (v.1,v.2.1)) (continuous_fst.prodMk continuous_snd.fst)
  have b : Continuous (fun v : ℝ × Pair => q.push v.1 v.2.1) :=
    q.push_regular.continuous.comp (f := fun v : ℝ × Pair => (v.1,v.2.1)) (continuous_fst.prodMk continuous_snd.fst)
  exact a.prodMk (b.clm_apply continuous_snd.snd)

def path {u : Pair} (hu : valid k m E R S u) (t : ℝ) : sectionSet k m E R S :=
  ⟨normalize k m E R (raw q t u),normal_mem h (carry q hm h hu t)⟩

def shift (t : ℝ) : C(sectionSet k m E R S,sectionSet k m E R S) where
  toFun v := path q hm h (u := v.val) ⟨v.property.1,independent v.property⟩ t
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro v
    have hv : valid k m E R S v.val := ⟨v.property.1,independent v.property⟩
    exact (normal_cont h (carry q hm h hv t)).comp (f := fun y : sectionSet k m E R S => raw q t y.val)
      ((raw_cont q).comp ((continuous_const (y := t)).prodMk continuous_subtypeVal)).continuousAt

theorem path_cont {u : Pair} (hu : valid k m E R S u) : Continuous (path q hm h hu) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (normal_cont h (carry q hm h hu t)).comp (f := fun r => raw q r u)
    ((raw_cont q).comp (continuous_id.prodMk (continuous_const (y := u)))).continuousAt

end Rim
#print axioms Rim.shift
#print axioms Rim.path_cont
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
