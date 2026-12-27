import NetOverlap
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

local notation "Obs" => C(pool E R,ℝ)

def avg (μ : Measure (pool E R)) [IsProbabilityMeasure μ] : Obs →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := by
    let := isCompact_iff_compactSpace.mp (pool_compact E R)
    exact integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' r f := integral_const_mul _ _

theorem positive {f : Obs} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg μ f := integral_nonneg h

theorem below {f g : Obs} (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g := by
  have a := positive (μ := μ) (f := g-f) (fun x => sub_nonneg.mpr (h x))
  rwa [map_sub,sub_nonneg] at a

def rms (μ : Measure (pool E R)) [IsProbabilityMeasure μ] (f : Obs) :=
  Real.sqrt (avg μ (f*f))

theorem rms_nn (μ : Measure (pool E R)) [IsProbabilityMeasure μ] (f : Obs) :
    0 ≤ rms μ f := Real.sqrt_nonneg _

theorem rms_sq (μ : Measure (pool E R)) [IsProbabilityMeasure μ] (f : Obs) :
    avg μ (f*f) = (rms μ f)^2 :=
  (Real.sq_sqrt (positive (μ := μ) (f := f*f) (fun x => mul_self_nonneg (f x)))).symm

theorem cs (μ : Measure (pool E R)) [IsProbabilityMeasure μ] (f g : Obs) :
    avg μ (f*g) ≤ rms μ f*rms μ g := by
  have h (a : ℝ) : 0 ≤ a^2*(rms μ f)^2-2*a*avg μ (f*g)+(rms μ g)^2 := by
    have l := positive (μ := μ) (f := (a • f-g)*(a • f-g))
      (fun x => mul_self_nonneg ((a • f-g) x))
    rw [show (a • f-g)*(a • f-g) = (a^2) • (f*f) - (2*a) • (f*g) + g*g by
      ext x; simp; ring] at l
    simpa only [map_add,map_sub,map_smul,smul_eq_mul,rms_sq] using l
  have hv := discrim_le_zero (a := (rms μ f)^2) (b := -2*avg μ (f*g))
    (c := (rms μ g)^2) (fun a => by linarith only [h a])
  unfold discrim at hv
  nlinarith only [hv,mul_nonneg (rms_nn μ f) (rms_nn μ g),
    sq_nonneg (avg μ (f*g)-rms μ f*rms μ g)]

#print axioms cs
end
end GlobalEnvZ.Crossing.Net
