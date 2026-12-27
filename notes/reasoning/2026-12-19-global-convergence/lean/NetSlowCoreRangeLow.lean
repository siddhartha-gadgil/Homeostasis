import NetSlowCoreWindow
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

def lowSize (k : Nine.Rates) (hi : ℝ) :=
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  windowSize hi (k 10) b g d f

theorem range_low (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    let ε := lowSize k hi
    0 < ε ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
        j 8*E ≤ hi → m+j 7 ≤ ε*min 1 (j 5*E) → ClassGlobal j m E R := by
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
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
  have hc := ceiling_pos hk
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  obtain ⟨pe,run⟩ := window phi h10 pb pg pd pf
  refine ⟨pe,?_⟩
  intro j hj eq
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have scale : j 8*ceiling j = k 8*ceiling k := by
    rw [← scaled_ceiling hj,eq,scaled_ceiling hk]
  refine run j hj ?_ ?_ ?_ ?_ e10
  · rw [e9,e10]; unfold f; field_simp
  · rw [e0,scale]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp

#print axioms range_low
end SlowCore
end
end GlobalEnvZ.Crossing.Net
