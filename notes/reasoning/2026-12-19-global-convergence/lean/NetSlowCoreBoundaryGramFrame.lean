import NetSlowCoreBoundaryGramFlow
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
variable (P : Robust.Form)

def tangent (v : Species) := envzCons v = 0 ∧ v ≠ 0
def coercive := ∀ v, tangent v → 0 < quad P v

theorem shifted_ne {w f : Species} (h : size w = 1)
    (o : ∑ i, f i * w i = 0) (c : ℝ) : w - c • f ≠ 0 := by
  intro e
  have eq : w = c • f := sub_eq_zero.mp e
  have j : size w = 0 := by
    calc
      _ = c * ∑ i, f i * w i := by
        rw [Finset.mul_sum]
        unfold size
        apply Finset.sum_congr rfl
        intro i _
        rw [sq,← mul_assoc]
        exact congrArg (fun y : Species => y i * w i) eq
      _ = 0 := by rw [o,mul_zero]
  exact one_ne_zero (h.symm.trans j)

theorem drop (pos : coercive P) {f w : Species} (hf : tangent f)
    (hw : envzCons w = 0) (sz : size w = 1) (ort : ∑ i, f i * w i = 0) :
    0 < gram P f w ∧ ∃ c : ℝ, tangent (w-c • f) ∧ polar P f (w-c • f) = 0 := by
  have q := pos f hf
  let c := polar P f w / quad P f
  have o : polar P f (w-c • f) = 0 := by
    rw [polar_shift]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ q.ne').symm
  have hv : tangent (w-c • f) :=
    ⟨by simp [map_sub,map_smul,hf.1,hw],shifted_ne sz ort c⟩
  refine ⟨?_,c,hv,o⟩
  rw [← gram_shift P f w c,gram,o,zero_pow (by decide : 2 ≠ 0),sub_zero]
  exact mul_pos q (pos _ hv)

theorem frame (pos : coercive P) {u : Pair} (hu : u ∈ liftSet k m E R (pool E R))
    (n : velocity k m E R u.1 ≠ 0) :
    tangent (velocity k m E R u.1) ∧ 0 < areaWeight P k m E R u ∧
      ∃ v, tangent v ∧ polar P (velocity k m E R u.1) v = 0 ∧
        fderiv ℝ (areaWeight P k m E R) u (areaField k m E R u) =
          planeSlope P (full k m u.1) (velocity k m E R u.1) v := by
  have hf : tangent (velocity k m E R u.1) := ⟨by simp [Projection.velocity_mass,hu.1.2],n⟩
  obtain ⟨pw,c,hv,o⟩ := drop P pos hf hu.2.2.1 hu.2.1 hu.2.2.2
  exact ⟨hf,pw,_,hv,o,area_rate P (k := k) (m := m) (E := E) (R := R) u c o⟩

end Rim
#print axioms Rim.frame
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
