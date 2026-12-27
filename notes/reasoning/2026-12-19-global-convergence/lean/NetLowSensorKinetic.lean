import NetLowSensorGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace LowSensor
open Coupled Coupled.Wide Profile Cube Partition

def Z (k : Nine.Rates) := k 0/k 1
def T (k : Nine.Rates) := k 2*Z k/(k 3+k 4)
def C (k : Nine.Rates) := k 4*T k/k 7
def H (k : Nine.Rates) := k 7*C k/k 10
def K (k : Nine.Rates) := (k 6+k 7)*C k/k 5
def output (k : Nine.Rates) := (k 9+k 10)*H k/k 8

theorem invert (hk : ∀ i, 0 < k i) :
    0 < output k ∧ rates (Z k) (T k) (C k) (H k) (K k) (output k)
      (k 0) (k 3) (k 6) (k 9) (k 10) = k := by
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
  have pz : 0 < Z k := by unfold Z; positivity
  have pt : 0 < T k := by unfold T; positivity
  have pc : 0 < C k := by unfold C; positivity
  have ph : 0 < H k := by unfold H; positivity
  have po : 0 < output k := by unfold output; positivity
  have f : k 10*H k/T k = k 4 := by unfold H C; field_simp
  have j : k 10*H k/C k = k 7 := by unfold H; field_simp
  refine ⟨po,?_⟩
  ext i
  fin_cases i <;> simp [rates,f,j]
  · unfold Z
    field_simp
  · unfold T
    field_simp
  · unfold K
    field_simp
  · unfold output
    field_simp

theorem kinetic : ∃ e : ℝ, 0 < e ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
    |Z k-2| ≤ e → |T k-5| ≤ e → |C k-3| ≤ e → |H k-1| ≤ e →
    40*output k ≤ K k → ∀ E R : ℝ, 0 < E → 4*E ≤ e*K k → |R/output k-4| ≤ e →
    ∃ x : Species, Growth.PositiveSteady k 0 E R x ∧ envzCons x = ![E,R] ∧
      x 6 = output k ∧ Chemical.Stable k 0 E R x := by
  obtain ⟨e,pe,_,u⟩ := uniform
  refine ⟨e,pe,?_⟩
  intro k hk hz ht hc hh ha
  obtain ⟨po,eq⟩ := invert hk
  have h := (u _ _ _ _ _ _ _ _ _ _ _ hz ht hc hh po ha (hk 0) (hk 3) (hk 6) (hk 9) (hk 10)).2
  rw [eq] at h
  exact h

#print axioms kinetic
end LowSensor
end
end GlobalEnvZ.Crossing.Net
