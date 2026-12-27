import NetWeakCaptureTest
import LeanTheory.Design.EnvZScarceSensor
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace WeakCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def gain (k : Nine.Rates) (R : ℝ) :=
  let f := 1/(k 9+k 10)
  let d := (1+k 8*R*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let l := 1/k 7
  1+k 8*((b+g+d+f+l)*((b+g)*R+(b+g+l)*R)/(b+g+d))

def radius (k : Nine.Rates) (R : ℝ) := Cut.limit k (fraction k R)/gain k R

theorem positive (hk : ∀ i, 0 < k i) (hr : 0 < R) : 0 < gain k R := by
  have p0 := hk 0
  have p1 := hk 1
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have p7 := hk 7
  have p8 := hk 8
  have p9 := hk 9
  have p10 := hk 10
  unfold gain
  dsimp only
  positivity

theorem radius_pos (hk : ∀ i, 0 < k i) (hr : 0 < R) : 0 < radius k R :=
  div_pos (feedback hk (budget hk hr).pos).2.1 (positive hk hr)

theorem scale_upper {I : ℝ} (hiR : I ≤ R) (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < I) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < I)
    (small : max (m/R) (k 5)*E < radius k R) : ClassGlobal k m E I := by
  have hR := hr.trans_le hiR
  let f := 1/(k 9+k 10)
  let d := (1+k 8*R*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let l := 1/k 7
  have p0 := hk 0
  have p1 := hk 1
  have p2 := hk 2
  have p3 := hk 3
  have p4 := hk 4
  have p7 := hk 7
  have p8 := hk 8
  have p9 := hk 9
  have p10 := hk 10
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pl : 0 < l := by unfold l; positivity
  apply test hiR hk he hr hm hy pb pg pd pf pl (by unfold f; field_simp)
    (by unfold d; field_simp) (by unfold g; field_simp)
    (by unfold b; field_simp) (by unfold l; field_simp)
  apply lt_of_le_of_lt _ ((lt_div_iff₀ (positive hk hR)).mp small)
  let u := max (m/R) (k 5)
  have cmp : estimate b g d f l k m E R ≤
      u*E+k 8*((b+g+d+f+l)*((b+g)*(u*R)*E+(b+g+l)*u*E*R)/(b+g+d)) := by
    have p5 := hk 5
    have mu : m ≤ u*R := (div_le_iff₀ hR).mp (le_max_left _ _)
    have ku : k 5 ≤ u := le_max_right _ _
    have pu := p5.trans_le ku
    unfold estimate
    gcongr
  apply cmp.trans
  change _ ≤ u*E*(1+k 8*((b+g+d+f+l)*((b+g)*R+(b+g+l)*R)/(b+g+d)))
  exact le_of_eq (by ring)

theorem scale (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R)
    (small : max (m/R) (k 5)*E < radius k R) : ClassGlobal k m E R :=
  scale_upper le_rfl hk he hr hm hy small

#print axioms radius_pos
#print axioms scale
end WeakCapture
end
end GlobalEnvZ.Crossing.Net
