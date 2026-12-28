import NetSlowCoreBoundaryAngular
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def liftSet (k : Nine.Rates) (m E R : ℝ) (S : Set Species) : Set Pair :=
  {u | u.1 ∈ S ∧ size u.2 = 1 ∧ envzCons u.2 = 0 ∧
    ∑ i, velocity k m E R u.1 i * u.2 i = 0}

theorem lift_compact (hs : IsCompact S) : IsCompact (liftSet k m E R S) := by
  have cv := (smooth_velocity k m E R).continuous
  have cs : Continuous (fun u : Pair => size u.2) := by unfold size; fun_prop
  have cl : IsClosed {u : Pair | size u.2 = 1 ∧ envzCons u.2 = 0 ∧
      ∑ i, velocity k m E R u.1 i * u.2 i = 0} :=
    (isClosed_eq cs continuous_const).inter
      ((isClosed_eq (envzCons.continuous_of_finiteDimensional.comp continuous_snd) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  have a := (hs.prod (isCompact_closedBall (0:Species) 1)).inter_right cl
  convert a using 1
  ext u
  change (u.1 ∈ S ∧ _) ↔ (u.1 ∈ S ∧ u.2 ∈ Metric.closedBall (0:Species) 1) ∧ _
  refine ⟨fun e => ⟨⟨e.1,?_⟩,e.2⟩,fun e => ⟨e.1.1,e.2⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have l : u.2 i ^ 2 ≤ size u.2 :=
    Finset.single_le_sum (f := fun j => u.2 j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [e.2.1] at l
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

def lifted (k : Nine.Rates) (m E R : ℝ) (u : Pair) : Pair :=
  (velocity k m E R u.1,angular (velocity k m E R u.1) (fderiv ℝ (velocity k m E R) u.1) u.2)

end Rim
#print axioms Rim.lift_compact
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
