import NetLowSensorShape
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace LowSensor
open Coupled Coupled.Wide Profile Cube Partition

theorem uniform : ∃ e : ℝ, 0 < e ∧ e ≤ 1/200 ∧
    ∀ z t c h a y A D I N O : ℝ, |z-2| ≤ e → |t-5| ≤ e → |c-3| ≤ e → |h-1| ≤ e →
    0 < y → 40*y ≤ a → 0 < A → 0 < D → 0 < I → 0 < N → 0 < O →
    let v := rates z t c h a y A D I N O
    (∀ j, 0 < v j) ∧ ∀ E R : ℝ, 0 < E → 4*E ≤ e*a → |R/y-4| ≤ e →
      ∃ x : Species, Growth.PositiveSteady v 0 E R x ∧ envzCons x = ![E,R] ∧
        x 6 = y ∧ Chemical.Stable v 0 E R x := by
  obtain ⟨δ,pd,cone⟩ := ClosedProfile.cone
  let e := min (1/200) (δ/602)
  have pe : 0 < e := by unfold e; positivity
  have le : e ≤ 1/200 := min_le_left _ _
  have d : 601*e < δ := by linarith [show e ≤ δ/602 from min_le_right _ _]
  refine ⟨e,pe,le,?_⟩
  intro z t c h a y A D I N O hz ht hc hh hy ha hA hD hI hN hO v
  have pz : 0 < z := by linarith [(abs_le.mp hz).1]
  have pt : 0 < t := by linarith [(abs_le.mp ht).1]
  have pc : 0 < c := by linarith [(abs_le.mp hc).1]
  have ph : 0 < h := by linarith [(abs_le.mp hh).1]
  have pa : 0 < a := by linarith
  have ch : c+h ≤ 6 := by linarith [(abs_le.mp hc).2,(abs_le.mp hh).2]
  refine ⟨(steady (E := y) (R := y) hy pz pt pc ph pa hy hy hA hD hI hN hO).1,?_⟩
  intro E R he small hu
  have lo : 3*y ≤ R := (le_div_iff₀ hy).mp (by linarith [(abs_le.mp hu).1])
  have hi : R ≤ 5*y := (div_le_iff₀ hy).mp (by linarith [(abs_le.mp hu).2])
  obtain ⟨s,r,hs,bs,hr,br,tx⟩ := root hy he pz pt pc ph ch pe le lo hi small
  obtain ⟨hk,hp⟩ := steady (E := E) (R := R) hs pz pt pc ph pa hy hr hA hD hI hN hO
  refine ⟨_,hp,tx,rfl,?_⟩
  have near := (close pe le hz ht hc hh hu (div_pos hs hy) ((div_le_iff₀ hy).mpr bs)).trans_lt d
  have hl : 1 ≤ y/(200*s) := (one_le_div (by positivity : 0 < 200*s)).mpr
    (by linarith [mul_le_mul_of_nonneg_right le hy.le])
  have hb : 10 ≤ a/r := (le_div_iff₀ hr).mpr (by linarith)
  have st := cone _ near s _ (a/r) hs hl hb v 0 E R hk le_rfl he (by linarith)
  rw [identify hy hs tx] at st
  exact st hp tx

#print axioms uniform
end LowSensor
end
end GlobalEnvZ.Crossing.Net
