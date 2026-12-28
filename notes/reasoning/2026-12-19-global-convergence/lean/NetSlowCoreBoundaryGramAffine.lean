import NetSlowCoreBoundaryGramPools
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

theorem affine_apply (k : Nine.Rates) (m : ℝ) (x y v : Species)
    (a b : ℝ) (ab : a+b = 1) :
    full k m (a • x + b • y) *ᵥ v =
      a • (full k m x *ᵥ v) + b • (full k m y *ᵥ v) := by
  simp only [← full_apply k m 0 0,Binding.jac,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show b = 1-a by linarith]
  module

theorem slope_affine (k : Nine.Rates) (m : ℝ) (x y f v : Species)
    (a b : ℝ) (ab : a+b = 1) :
    planeSlope P (full k m (a • x + b • y)) f v =
      a * planeSlope P (full k m x) f v + b * planeSlope P (full k m y) f v := by
  simp only [planeSlope,Robust.rate,affine_apply k m x y _ a b ab,mulVec_add,mulVec_smul,
    dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

def regionP (k : Nine.Rates) (m : ℝ) : Set Species :=
  {x | ∀ f, tangent f → Planes P (full k m x) f}

theorem combine_planes {X Y Z : Robust.Form} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ab : a+b = 1) (j : ∀ f v, planeSlope P Z f v =
      a * planeSlope P X f v + b * planeSlope P Y f v)
    (hx : ∀ f, tangent f → Planes P X f) (hy : ∀ f, tangent f → Planes P Y f) :
    ∀ f, tangent f → Planes P Z f := by
  intro f hf
  constructor
  intro v hv o
  rw [j]
  exact convex_Iio (0:ℝ) ((hx f hf).test v hv o) ((hy f hf).test v hv o) ha hb ab

theorem region_convex (k : Nine.Rates) (m : ℝ) : Convex ℝ (regionP P k m) := by
  intro x hx y hy a b ha hb ab
  exact combine_planes P ha hb ab (fun f v => slope_affine P k m x y f v a b ab) hx hy

end Rim
#print axioms Rim.region_convex
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
