import NetAllCaptureRadius
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

theorem scale_upper {I : ℝ} (hiR : I ≤ R) (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < I) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < I)
    (small : k 5*(R+E) < threshold k R) : ClassGlobal k m E I := by
  have hR := hr.trans_le hiR
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  let l := b+g+(b+g+d+f+1)+1
  let q := floorRate k R
  let ρ := WeakCapture.radius k R
  change k 5*(R+E) < min ρ (q/(l+fee k R f)) at small
  obtain ⟨lo,hi⟩ := lt_min_iff.mp small
  have pr : 0 < ρ := WeakCapture.radius_pos hk hR
  rcases lt_or_ge (m*E) (R*ρ) with low|high
  · apply WeakCapture.scale_upper hiR hk he hr hm hy
    rw [max_mul_of_nonneg _ _ he.le]
    apply max_lt
    · rw [div_mul_eq_mul_div,div_lt_iff₀ hR]
      change m*E < ρ*R
      linarith only [low]
    change k 5*E < ρ
    linarith only [lo,mul_pos (hk 5) hR]
  have pm : 0 < m := pos_of_mul_pos_left ((mul_pos hR pr).trans_le high) he.le
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pc : 0 < cost k R := by unfold cost; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pf : 0 < f := by unfold f; positivity
  have pl : 0 < l := by unfold l; positivity
  have pq : 0 < q := by
    change 0 < min 1 (min (k 7) (k 8*k 1*(R*ρ)/cost k R))
    positivity
  have hq : q ≤ 1 ∧ q ≤ k 7 ∧ q ≤ k 8*k 1*(R*ρ)/cost k R :=
    ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have cap := ((le_div_iff₀ pc).mp hq.2.2).trans
    (mul_le_mul_of_nonneg_left high (mul_pos h8 h1).le)
  have capI : q*cost k I ≤ k 8*k 1*(m*E) := by
    apply le_trans _ cap
    unfold cost
    gcongr
  have smallI : k 5*(I+E) < q/(l+fee k I f) := by
    have h5 := hk 5
    unfold fee at hi ⊢
    apply lt_of_le_of_lt _ (hi.trans_le (show q/(l+(1+k 9/k 10)*R*k 8*(2*f+1)) ≤ q/(l+(1+k 9/k 10)*I*k 8*(2*f+1)) by gcongr))
    gcongr
  exact above hk pm he hr pb pg pd pf pl (by unfold d; field_simp)
    (by unfold g; field_simp) (by unfold b; field_simp) (by unfold f; field_simp)
    rfl pq hq.1 hq.2.1 capI smallI

theorem scale (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R)
    (small : k 5*(R+E) < threshold k R) : ClassGlobal k m E R :=
  scale_upper le_rfl hk he hr hm hy small

#print axioms scale_upper
#print axioms scale
end AllCapture
end
end GlobalEnvZ.Crossing.Net
