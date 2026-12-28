import NetSlowCoreBoundaryEnvelopeSafe
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
namespace Envelope
variable {ι : Type} [Fintype ι]

variable {W : ι → Pair → ℝ} {F : Pair → ℝ}

structure Weight (F : Pair → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  nonneg : ∀ u, 0 ≤ F u
  shift : ∀ f v (c : ℝ), F (f,v - c • f) = F (f,v)
  scale : ∀ f v (c : ℝ), F (f,c • v) = c^2 * F (f,v)
  joint : ∀ u (c : ℝ), F (c • u) = c^4 * F u

def frame (k : Nine.Rates) (m E R : ℝ) (u : Pair) : Pair := (velocity k m E R u.1,u.2)

def pull (k : Nine.Rates) (m E R : ℝ) (F : Pair → ℝ) := F ∘ frame k m E R

def both (J : Species → Species) (u : Pair) : Pair := (J u.1,J u.2)

theorem valid (h : Weight F) :
    AreaTest k m E R (pull k m E R F) ∧ Transverse.quadratic (pull k m E R F) ∧
    ContDiff ℝ 1 (pull k m E R F) := by
  have s : ContDiff ℝ 1 (frame k m E R) :=
    ((smooth_velocity k m E R).comp
      contDiff_fst).prodMk contDiff_snd
  have d := h.smooth.comp s
  refine ⟨⟨d.continuous,?_,fun _ _ _ => h.shift _ _ _⟩,fun _ _ _ => h.scale _ _ _,d⟩
  intro x
  simpa [pull,frame] using h.scale (velocity k m E R x) 0 0

theorem pull_rate (h : Weight F) (u : Pair) :
    fderiv ℝ (pull k m E R F) u (areaField k m E R u) =
      fderiv ℝ F (frame k m E R u) (both (fderiv ℝ (velocity k m E R) u.1)
        (frame k m E R u)) := by
  have a := ((smooth_velocity k m E R).differentiable (by norm_num) u.1).hasFDerivAt
  have b := (a.comp u (hasFDerivAt_fst)).prodMk (hasFDerivAt_snd)
  have c := (h.smooth.differentiable one_ne_zero (frame k m E R u)).hasFDerivAt.comp u b
  rw [show fderiv ℝ (pull k m E R F) u = _ from c.fderiv]
  rfl

end Envelope
end Rim
#print axioms Rim.Envelope.pull_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
