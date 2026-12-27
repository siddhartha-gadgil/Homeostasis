import NetJointStockCeiling
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

def price (k : Nine.Rates) :=
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let l := 1/k 7
  1+(b+g+d+f+l)*((b+g)+(b+g+l))/(b+g+d)

def lowRate (k : Nine.Rates) := min 1 (Cut.limit k (fraction k (ceiling k))/price k)

theorem price_pos (hk : ∀ i, 0 < k i) : 0 < price k := by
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
  have pc := ceiling_pos hk
  unfold price
  dsimp only
  positivity

theorem low_pos (hk : ∀ i, 0 < k i) : 0 < lowRate k :=
  lt_min zero_lt_one (div_pos (feedback hk (budget hk (ceiling_pos hk)).pos).2.1 (price_pos hk))

theorem low (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (weak : k 5*E < lowRate k)
    (slow : k 8*(k 5*E*R) < lowRate k) (limited : k 8*(m*E) < lowRate k) :
    ClassGlobal k m E R := by
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let l := 1/k 7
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
  have pc := ceiling_pos hk
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pl : 0 < l := by unfold l; positivity
  have le : lowRate k ≤ 1 := min_le_left _ _
  apply JointStock.test pc hk he hr hm hy
    (fun _ => capped hk he hm (limited.le.trans le) (slow.le.trans le))
    pb pg pd pf pl (by unfold f; field_simp) (by unfold d; field_simp)
    (by unfold g; field_simp) (by unfold b; field_simp) (by unfold l; field_simp)
  let u := max (k 5*E) (max (k 8*(k 5*E*R)) (k 8*(m*E)))
  have sm : u < lowRate k := max_lt weak (max_lt slow limited)
  apply lt_of_le_of_lt _ ((lt_div_iff₀ (price_pos hk)).mp (lt_min_iff.mp sm).2)
  have w : k 5*E ≤ u := le_max_left _ _
  have s : k 8*(k 5*E*R) ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have t : k 8*(m*E) ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have cmp : k 8*((b+g)*m*E+(b+g+l)*k 5*E*R) ≤ u*((b+g)+(b+g+l)) := by
    linarith only [mul_le_mul_of_nonneg_left s (add_pos (add_pos pb pg) pl).le,
      mul_le_mul_of_nonneg_left t (add_pos pb pg).le]
  unfold WeakCapture.estimate
  change _ ≤ u*(1+(b+g+d+f+l)*((b+g)+(b+g+l))/(b+g+d))
  rw [mul_add u,mul_one]
  apply add_le_add w
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : 0 < b+g+d)]
  linarith only [mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ b+g+d+f+l)]

#print axioms low_pos
#print axioms low
end JointStock
end
end GlobalEnvZ.Crossing.Net
