import NetSlowCoreQuiet
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

set_option maxHeartbeats 1800000 in
theorem joint_small (hk : ∀ i, 0 < k i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 7 < δ → j 8*capacity j E R < δ → Cut.ClassGlobal j m E R := by
  let d := 1/k 0
  let g := k 1*d/k 2
  let b := k 3*g/k 4
  let β := k 10/(k 9+k 10)
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h9 := hk 9
  have h10 := hk 10
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pβ : 0 < β := by unfold β; positivity
  let H := k 8*ceiling k
  have ph : 0 < H := mul_pos (hk 8) (ceiling_pos hk)
  let W := 4*(1+H*(b+g))
  let N := W*(k 0+H+1)*(k 1+k 2+1)/(β*k 1)
  let M := max (2*(N+1+H)) (4*(1+W)*N)
  let L := min (1/4) ((1/8)/(1+H*(b+g+d)))
  have pw : 0 < W := by unfold W; positivity
  have pn : 0 < N := by unfold N; positivity
  have pm : 0 < M := by unfold M; positivity
  have pl : 0 < L := by unfold L; positivity
  obtain ⟨σ,pσ,swing⟩ := quiet hk pl
  obtain ⟨η,pη,run⟩ := capacity_global hk pm
  refine ⟨min σ (min η (1/W)),by positivity,?_⟩
  intro j hj eq E R m he hr hm hy slow small
  obtain ⟨s₁,h⟩ := lt_min_iff.mp slow
  obtain ⟨s₂,s₃⟩ := lt_min_iff.mp h
  rcases le_or_gt (j 8*capacity j E R) (M*j 7) with cap|cap
  · exact run j hj eq E R m he hr hm hy cap s₂
  by_contra fail
  apply fail
  apply Cut.class_global hj he hr hm hy
  intro S hs hw
  obtain ⟨mass,out,bd⟩ := swing j hj eq E R m he hr hm s₁ (small.trans_le (min_le_left _ _))
    fail S hs hw
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  refine tilt_collapse hj hm hs pb pg pd pβ ?_ ?_ ?_ ?_ ?_ out (min_le_left _ _) ?_ ph bd ?_
  · unfold β; rw [div_le_one (add_pos h9 h10)]; linarith only [h9]
  · rw [e0]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp
  · rw [e9,e10]; unfold β; field_simp
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+H*(b+g+d))).mp (min_le_right _ _)
  intro z hz
  change W*j 7 < _
  rcases lt_or_ge (W*j 7) m with l|l
  · exact l.trans_le (le_add_of_nonneg_right (mul_nonneg (mul_pos pβ (hj 8)).le (hs.nonneg z hz 0)))
  have one : m ≤ 1 := l.trans (by rw [mul_comm]; exact ((lt_div_iff₀ pw).mp s₃).le)
  apply lt_of_lt_of_le _ (le_add_of_nonneg_left hm)
  refine removal_floor hj he hm one hs hz pβ ph out
    (fun u hu => fill (N := N) hj he hr hs hu pw mass out (le_max_left _ _) ph (le_max_right _ _) cap l) ?_
  rw [e0,e1,e2]
  unfold N
  rw [mul_div_cancel₀ _ (mul_pos pβ h1).ne']

theorem flux_global (hk : ∀ i, 0 < k i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      speed j E R < δ → j 8*capacity j E R < δ → Cut.ClassGlobal j m E R := by
  obtain ⟨L,pl,run⟩ := joint_small hk
  refine ⟨min L (cutoff k L),lt_min pl (positive hk pl),?_⟩
  intro j hj eq E R m he hr hm hy slow small
  rcases lt_or_ge (j 7) L with l|l
  · exact run j hj eq E R m he hr hm hy l (small.trans_le (min_le_left _ _))
  have e : cutoff j L = cutoff k L := by rw [← cutoff_eq hj,eq,cutoff_eq hk]
  exact SlowCore.global hj he hr hm hy pl (by linarith only [l,hj 6])
    (by rw [e]; exact slow.trans_le (min_le_right _ _))
    (by rw [e]; exact small.trans_le (min_le_right _ _))

#print axioms joint_small
#print axioms flux_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
