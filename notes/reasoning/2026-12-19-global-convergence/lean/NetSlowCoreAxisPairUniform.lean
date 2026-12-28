import NetSlowCoreAxisPairMargin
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


open Critical.Copy
variable {ν δ : ℝ}

set_option maxHeartbeats 2200000 in
theorem pair_uniform (pw : 0 < W) (pe : 0 < ε) :
    ∃ q > 0, ∀ {k : Nine.Rates} {m E Q : ℝ} {S : Set Species},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      (∀ u ∈ S, u 0 ≤ Q) → k 8*Q ≤ q*(k 9+k 10) → m*(k 9+k 10) ≤ k 8*Q*centerLimit W →
      (∀ u ∈ S, |u 6-Growth.Y k| ≤ q*Growth.Y k) →
      ∃ p ν B d, PairTest k m E p ν B d S ∧ p ≤ ε ∧ d ≤ ε := by
  let ν := min 1 (min (1/(2*W)) (1/(4*W^4)))
  have pv : 0 < ν := by unfold ν; positivity
  have sv : ν ≤ 1 := min_le_left _ _
  have h : ν ≤ min (1/(2*W)) (1/(4*W^4)) := min_le_right _ _
  have h1 : 2*ν*W ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp (h.trans (min_le_left _ _))]
  have h2 : 4*ν*W^4 ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp (h.trans (min_le_right _ _))]
  let B := 4/ν
  have pb : 0 < B := by unfold B; positivity
  have big : ν*B = 4 := mul_div_cancel₀ _ pv.ne'
  have b : 1 ≤ B := by linarith only [mul_le_mul_of_nonneg_right sv pb.le,big]
  let p := min 1 ε
  have pp : 0 < p := lt_min zero_lt_one pe
  let d := min ε (ν/(16*W))
  have pd : 0 < d := by unfold d; positivity
  have low : 16*d*W ≤ ν := by
    have u : d ≤ ν/(16*W) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp u]
  let G := W*(W^4*(3*B)+(2+B))
  have pg : 0 < G := by unfold G; positivity
  have pc : 0 < centerLimit W := by unfold centerLimit centerSlope; positivity
  let q := min (1/32) (min (d/4/centerLimit W) (p*d/4/G))
  have pq : 0 < q := by unfold q; positivity
  have qs : q ≤ 1/32 := min_le_left _ _
  have qu : q ≤ min (d/4/centerLimit W) (p*d/4/G) := min_le_right _ _
  have qm := (le_div_iff₀ pc).mp (qu.trans (min_le_left _ _))
  have qg := (le_div_iff₀ pg).mp (qu.trans (min_le_right _ _))
  refine ⟨q,pq,?_⟩
  intro k m E Q S hk w o cap dose growth near
  have n := add_pos (hk 9) (hk 10)
  refine ⟨p,ν,B,d,⟨pp,min_le_left _ _,pv,sv,b,big.ge,pd,?_,?_,?_,?_⟩,
    min_le_right _ _,min_le_left _ _⟩
  · apply le_of_mul_le_mul_right _ n
    linarith only [growth,mul_le_mul_of_nonneg_right dose pc.le,mul_le_mul_of_nonneg_right qm n.le]
  · intro u hu
    linarith only [dose,mul_le_mul_of_nonneg_right qs n.le,
      mul_le_mul_of_nonneg_left (cap u hu) (hk 8).le]
  · intro v hv
    apply pair_margin hk ?_ w pv sv h1 h2 pd low
    linarith only [(abs_le.mp (near v hv)).2,mul_le_mul_of_nonneg_right qs (Growth.Y_pos hk).le,
      Growth.Y_pos hk]
  intro u hu v hv
  apply (pair_gain hk w o pb pq ((mul_le_mul_of_nonneg_left (cap v hv) (hk 8).le).trans dose) (near u hu)).trans
  unfold G at qg
  linarith only [qg]

#print axioms pair_uniform
end
end GlobalEnvZ.Crossing.Net.SlowCore
