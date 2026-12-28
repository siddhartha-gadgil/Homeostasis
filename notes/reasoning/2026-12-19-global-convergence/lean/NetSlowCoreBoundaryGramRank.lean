import NetSlowCoreBoundaryGramBessel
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

structure OneMode (J : Robust.Form) : Prop where
  bound : ∃ a > (0:ℝ), ∃ L : Species →ₗ[ℝ] ℝ, ∀ x, tangent x →
    Robust.rate P J x + a * quad P x ≤ (L x)^2 ∧ (L x)^2 < 2*a * quad P x

theorem one_mode (pos : coercive P) {J : Robust.Form} (j : OneMode P J)
    (f : Species) (hf : tangent f) : Planes P J f := by
  obtain ⟨a,pa,L,h⟩ := j.bound
  constructor
  intro v hv o
  have e := bessel P pos L (mul_pos two_pos pa) (fun x hx => (h x hx).2) hf hv o
  have b := (add_le_add (mul_le_mul_of_nonneg_right (h f hf).1 (pos v hv).le)
    (mul_le_mul_of_nonneg_left (h v hv).1 (pos f hf).le)).trans_lt e
  unfold planeSlope
  linarith only [b]

theorem nine_modes (par : legal (k,m,E,R)) (pos : coercive P)
    (test : ∀ a ∈ tips E, ∀ b ∈ tips R,
      OneMode P (full k m (donor a.1 a.2 + substrate b.1 b.2))) :
    safe (k,m,E,R) := by
  apply nine_planes P par pos
  intro a ha b hb
  exact one_mode P pos (test a ha b hb)

end Rim
#print axioms Rim.nine_modes
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
