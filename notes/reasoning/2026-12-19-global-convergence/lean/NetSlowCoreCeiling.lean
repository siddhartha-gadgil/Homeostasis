import NetSlowCoreLoad
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}

def ceiling (k : Nine.Rates) :=
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  Growth.Y k + (b+g+d+f+f*Cut.factor k)*((b+g)+(b+g+f))/(k 8*f)

theorem ceiling_pos (hk : ∀ i, 0 < k i) : 0 < ceiling k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have y := Growth.Y_pos hk
  have h := Cut.factor_pos hk
  unfold ceiling
  dsimp only
  positivity

def headroom (k : Nine.Rates) (ρ : ℝ) :=
  Growth.Y k + (ceiling k - Growth.Y k)*ρ

theorem capped {P ρ : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (low : k 8*(m*E) ≤ ρ) (slow : k 8*P ≤ ρ)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (flux : ∀ z ∈ S, k 7*z 5 ≤ P)
    (x : Species) (hx : x ∈ S) : x 6 ≤ headroom k ρ := by
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pk := Cut.factor_pos hk
  have h := load_bound (H := 0) hk he hm hs hw flux pb pg pd pf pf.le
    (by unfold f; field_simp; ring) (by unfold d; field_simp; ring)
    (by unfold g; field_simp) (by unfold b; field_simp) (by intros; simp) x hx
  unfold headroom
  rw [show ceiling k - Growth.Y k = (b+g+d+f+f*Cut.factor k)*((b+g)+(b+g+f))/(k 8*f) by
    unfold ceiling
    dsimp only
    exact add_sub_cancel_left _ _,div_mul_eq_mul_div]
  change x 6 ≤ Growth.Y k + (b+g+d+f+f*Cut.factor k)*((b+g)+(b+g+f))*ρ/(k 8*f)
  rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos h8 pf)]
  have cmp : k 8*((b+g)*m*E+(b+g+f)*P) ≤ ((b+g)+(b+g+f))*ρ := by
    linarith only [mul_le_mul_of_nonneg_left low (add_pos pb pg).le,
      mul_le_mul_of_nonneg_left slow (add_pos (add_pos pb pg) pf).le]
  linarith only [mul_le_mul_of_nonneg_left h h8.le,
    mul_nonneg (mul_pos h8 (add_pos (add_pos pb pg) pd)).le (hs.nonneg x hx 0),
    mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ b+g+d+f+f*Cut.factor k)]

#print axioms capped
end SlowCore
end
end GlobalEnvZ.Crossing.Net
