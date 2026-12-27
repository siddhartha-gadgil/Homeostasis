import VariationAreaTest
import VariationSphere
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

def sectionSet (k : Nine.Rates) (m E R : ℝ) (S : Set Species) : Set Pair :=
  {u | u.1 ∈ S ∧ ‖u.2‖ = 1 ∧ envzCons u.2 = 0 ∧
    ∑ i, velocity k m E R u.1 i * u.2 i = 0}

theorem compact (h : IsCompact S) : IsCompact (sectionSet k m E R S) := by
  have cv : Continuous (velocity k m E R) :=
    (smooth k E R).continuous.snd.comp (f := fun x : Species => (m,x))
      (continuous_const.prodMk continuous_id)
  have cl : IsClosed {u : Pair | envzCons u.2 = 0 ∧
      ∑ i, velocity k m E R u.1 i * u.2 i = 0} :=
    (isClosed_eq (envzCons.continuous_of_finiteDimensional.comp continuous_snd) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have a := (h.prod (isCompact_sphere (0:Species) 1)).inter_right cl
  convert a using 1
  ext u
  simp [sectionSet,and_assoc]

def coeff (f w : Species) := (∑ i, f i * w i) / (∑ i, f i ^ 2)
def strip (f w : Species) := w - coeff f w • f
def unit (f w : Species) := ‖strip f w‖⁻¹ • strip f w

theorem orthogonal {f : Species} (hf : f ≠ 0) (w : Species) :
    ∑ i, f i * strip f w i = 0 := by
  have z : ∑ i, f i ^ 2 ≠ 0 := by
    intro e
    apply hf
    funext j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg _)).mp e j (Finset.mem_univ _))
  calc
    _ = (∑ i, f i * w i) - coeff f w * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [strip,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    _ = 0 := by rw [coeff,div_mul_cancel₀ _ z,sub_self]

theorem nz {u : Pair} (tr : transversePair k m E R u) :
    strip (velocity k m E R u.1) u.2 ≠ 0 := sub_ne_zero.mpr (tr.2 _)

theorem member (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {u : Pair} (hu : u.1 ∈ S) (tr : transversePair k m E R u) :
    (u.1,unit (velocity k m E R u.1) u.2) ∈ sectionSet k m E R S := by
  have z := norm_pos_iff.mpr (nz tr)
  refine ⟨hu,by simp [unit,norm_smul,z.ne'],?_,?_⟩
  · simp [unit,strip,map_sub,map_smul,tr.1,Projection.velocity_mass,h.1.totals _ hu]
  let f := velocity k m E R u.1
  change ∑ i, f i * unit f u.2 i = 0
  simp only [unit,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (f _) (‖strip f u.2‖⁻¹)]
  rw [← Finset.mul_sum,orthogonal (no _ hu),mul_zero]

#print axioms member
end Transverse
end
end GlobalEnvZ.Variation
