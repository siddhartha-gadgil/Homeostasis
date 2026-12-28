import NetSlowCoreThrough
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

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}

theorem band_seven (k : Nine.Rates) : bandCut (seven k) l B = bandCut k l B := by
  simp [bandCut,bandEps,bandCoeff,dampFloor,dampTop,weight3,seven]

theorem ref_seven (k : Nine.Rates) : refCap (seven k) M = refCap k M := by
  simp [refCap,seven]

theorem cap_seven (hk : ∀ i, 0 < k i) : capBound (seven k) M = capBound k M := by
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h10 := hk 10
  have y : Growth.Y (seven k) = k 8*Growth.Y k := by
    simp [Growth.Y,envzACRValue,seven]
    field_simp
  simp only [capBound,ref_seven,y]
  simp [seven,Cut.factor,Sensor.ratio,Critical.β]

set_option maxHeartbeats 1600000 in
theorem effective_through_uniform (hk : ∀ i, 0 < k i) (pq : 0 < q) (pm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      ∀ v ∈ pool E R, velocity j m E R v = 0 → j 8*(m*E) ≤ M →
      q ≤ j 8*(j 7*v 5) → j 8*(j 7*v 5) ≤ M → speed j E R < δ → Cut.ClassGlobal j m E R := by
  let B := max 1 (max (refCap k M) (capBound k M))
  have big : 1 ≤ B := le_max_left _ _
  have pb := zero_lt_one.trans_le big
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h10 := hk 10
  let l := min (q/(8*B)) (k 1*q/(2*(k 0+1)*k 2))
  have pl : 0 < l := by unfold l; positivity
  have pc := (band_pos hk pl pb).2.2.2
  let δ := min 1 (min (q/M) (min (k 1*k 10*q/(2*k 2*M))
    (min (q/2/B) (min (k 10*l/B) (bandCut k l B)))))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro j hj eq E R m he hr hm hy v hv steady syn low flow small
  simp only [δ,lt_min_iff] at small
  obtain ⟨one,s1,s2,s3,s4,s5⟩ := small
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e10 : j 10 = k 10 := congrFun eq 10
  refine through_global hj he hr hm hy hv steady pq syn low flow big ?_ ?_ pl ?_ ?_ one.le
    ((lt_div_iff₀ pm).mp s1).le ?_ ((lt_div_iff₀ pb).mp s3).le ?_ ?_
  · rw [← ref_seven j,eq,ref_seven]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · rw [← cap_seven hj,eq,cap_seven hk]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact (le_div_iff₀' (by positivity : 0 < 8*B)).mp (min_le_left _ _)
  · rw [e0,e1,e2]
    exact (le_div_iff₀' (by positivity : 0 < 2*(k 0+1)*k 2)).mp (min_le_right _ _)
  · rw [e2,e1,e10]
    linarith only [(lt_div_iff₀ (show 0 < 2*k 2*M by positivity)).mp s2]
  · rw [e10]
    exact ((lt_div_iff₀ pb).mp s4).le
  rw [← band_seven j,eq,band_seven]
  exact s5

theorem through_uniform (hk : ∀ i, 0 < k i) (pq : 0 < q) (pm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      ∀ v ∈ pool E R, velocity j m E R v = 0 → j 8*(m*E) ≤ M →
      q ≤ j 8*(j 7*v 5) → j 8*(j 7*v 5) ≤ M → j 7 < δ → Cut.ClassGlobal j m E R := by
  obtain ⟨δ,p,run⟩ := effective_through_uniform hk pq pm
  refine ⟨δ,p,?_⟩
  intro j hj eq E R m he hr hm hy v hv steady syn low flow small
  exact run j hj eq E R m he hr hm hy v hv steady syn low flow
    (lt_of_le_of_lt (min_le_left _ _) small)

#print axioms effective_through_uniform
#print axioms through_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore
