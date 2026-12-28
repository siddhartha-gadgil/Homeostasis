import NetSlowCoreBoundaryTrialStable
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def planeRate (k : Nine.Rates) (m E R c : ℝ) (u : Pair) :=
  speed k m E R u * instant k m E R u + c * longitudinal k m E R u.1

theorem plane_cont (c : ℝ) : Continuous (planeRate k m E R c) := by
  have cv := (smooth_velocity k m E R).continuous
  have cj := (smooth_velocity k m E R).continuous_fderiv (by norm_num)
  have cl : Continuous (longitudinal k m E R) := by unfold longitudinal sigma; fun_prop
  exact (continuous_speed.mul continuous_instant).add (continuous_const.mul (cl.comp continuous_fst))

theorem probe_near {F : Species → Species} (cf : Continuous F)
    {x v : Species} (hf : F x ≠ 0) (hv : size v = 1)
    (o : ∑ i, F x i * v i = 0) :
    Tendsto (fun y => direction (strip (F y) v)) (𝓝 x) (𝓝 v) := by
  have a : Continuous (fun y => ∑ i, F y i * v i) := by fun_prop
  have b : Continuous (fun y => ∑ i, F y i ^ 2) := by fun_prop
  have d : ContinuousAt (fun y => Transverse.coeff (F y) v) x :=
    a.continuousAt.div b.continuousAt (size_pos hf).ne'
  have j : ContinuousAt (fun y => strip (F y) v) x :=
    continuousAt_const.sub (d.smul cf.continuousAt)
  have e : strip (F x) v = v := by simp [strip,Transverse.coeff,o]
  have cs : Continuous size := by unfold size; fun_prop
  have s : ContinuousAt (fun y => size (strip (F y) v)) x := cs.continuousAt.comp j
  have l := s.log (by simp [e,hv])
  have u : ContinuousAt (fun y => direction (strip (F y) v)) x :=
    (Real.continuous_exp.continuousAt.comp (l.div_const 2).neg).smul j
  simpa only [e,direction,scale,hv,Real.log_one,zero_div,neg_zero,Real.exp_zero,one_smul]
    using u.tendsto

end Rim
#print axioms Rim.probe_near
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
