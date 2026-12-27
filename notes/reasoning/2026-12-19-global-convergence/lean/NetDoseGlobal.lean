import NetDoseNormalize
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

theorem uniform : ∃ e : ℝ, 0 < e ∧ e ≤ 1/10 ∧
    ∀ (s L B : ℝ), 0 < s → 1 ≤ L → 10 ≤ B →
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ i, 0 < k i) → 0 < m →
    Growth.PositiveSteady k m E R (ref s L B) →
    ∀ E' R' : ℝ, 0 < E' → 0 < R' → nearby e E R E' R' → Robust.good (k,m,E',R') := by
  obtain ⟨δ,pd,cone⟩ := Partition.cone
  let e := min (1/10) (δ/20000)
  have pe : 0 < e := by unfold e; positivity
  have le : e ≤ 1/10 := min_le_left _ _
  have d : 18100*e < δ := by linarith [show e ≤ δ/20000 from min_le_right _ _]
  refine ⟨e,pe,le,?_⟩
  intro s L B hs hl hb k m E R hk hm hp E' R' pu pv h
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk hm pu pv
  let v : Species := delta (ref s L B) x
  have z : dist (shape L v) sample < δ :=
    lt_of_le_of_lt (distance hl pe.le (sensitivity hs hl hb hk hm pe.le le hp hx h)) d
  have pos : 0 < 1+v 3 := by
    apply pos_of_mul_pos_right _ (hp.1 3).le
    rw [show ref s L B 3*(1+v 3) = x 3 from recover hp.1 x 3]
    exact hx.1 3
  have more : shape L v 3 ≤ B*(1+v 3) := mul_le_mul_of_nonneg_right hb pos.le
  apply cone _ z s L _ hs hl more k m E' R' hk hm pu pv
  rw [show s • Partition.stretch (shape L v) L (B*(1+v 3)) = x from identify hl hp.1 x]
  exact hx

theorem reference {L B : ℝ} (hs : 0 < s) (hl : 1 ≤ L) (hb : 10 ≤ B) :
    ∀ j, 0 < ref s L B j := by
  have b : 0 < B := by linarith
  have r : 0 < 600*L-3 := by linarith
  have y : 0 < 200*L-1 := by linarith
  intro j
  fin_cases j <;> simp [ref] <;> positivity

theorem realize {L B A D I N O : ℝ} (hs : 0 < s) (hl : 1 ≤ L) (hb : 10 ≤ B)
    (hm : 0 < m) (ha : 0 < A) (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (ho : 0 < O) :
    let p := ref s L B
    let k := build p m A D I N O
    (∀ j, 0 < k j) ∧ Growth.PositiveSteady k m (s*(B+12)) (s*(800*L)) p := by
  apply Profile.realize (reference hs hl hb) _ hm ha hd hi hn ho
  ext j
  fin_cases j <;> simp [envzCons,ref] <;> ring

#print axioms uniform
#print axioms realize
end Dose
end
end GlobalEnvZ.Crossing.Net
