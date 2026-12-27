import NetJointStockHigh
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

theorem scale (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R)
    (small : k 5*(R+E) < rate k) (slow : k 8*(k 5*E*R) < rate k) :
    ClassGlobal k m E R := by
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  let l := b+g+(b+g+d+f+1)+1
  let q := floor k
  let H := (1+k 9/k 10)*(2*f+1)
  change k 5*(R+E) < min (lowRate k) (q/(l+H)) at small
  change k 8*(k 5*E*R) < min (lowRate k) (q/(l+H)) at slow
  obtain ⟨lo,hi⟩ := lt_min_iff.mp small
  obtain ⟨u,v⟩ := lt_min_iff.mp slow
  rcases lt_or_ge (k 8*(m*E)) (lowRate k) with low'|big
  · exact low hk he hr hm hy (by linarith only [lo,mul_pos (hk 5) hr]) u low'
  have pm : 0 < m := pos_of_mul_pos_left
    (pos_of_mul_pos_right ((low_pos hk).trans_le big) (hk 8).le) he.le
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
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pf : 0 < f := by unfold f; positivity
  have pl : 0 < l := by unfold l; positivity
  have ps : 0 < loss k := by unfold loss; dsimp only; positivity
  have pay : q ≤ k 1*lowRate k/((k 1+k 2+1)*(k 0+1+loss k)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact high hk pm he hr pb pg pd pf pl (by unfold d; field_simp)
    (by unfold g; field_simp) (by unfold b; field_simp) (by unfold f; field_simp)
    rfl (level hk) (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    (((le_div_iff₀ (by positivity)).mp pay).trans (mul_le_mul_of_nonneg_left big h1.le)) hi v

#print axioms scale
end JointStock
end
end GlobalEnvZ.Crossing.Net
