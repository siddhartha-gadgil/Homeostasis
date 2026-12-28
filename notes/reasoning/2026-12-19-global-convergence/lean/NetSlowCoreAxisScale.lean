import NetSlowCoreAxisPeaks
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


def axisCost (P : ℝ) := 4+2*P+spanCost P*P
theorem axis_cost (pp : 1 ≤ P) : 4 ≤ axisCost P := by
  have p := zero_lt_one.trans_le pp
  unfold axisCost spanCost carry
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

set_option maxHeartbeats 1800000 in
theorem axis_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M) (bh : ∀ z ∈ S, |(z-v) 7| ≤ M) :
    |(u-v) 0| ≤ axisCost P*M ∧ |mobile (u-v)| ≤ axisCost P*M ∧
    m*|mobile (u-v)-Cut.total (u-v)| ≤ P*axisCost P*M := by
  have mn := (abs_nonneg _).trans (bh u hu)
  have p := zero_lt_one.trans_le w.unit
  have sc : 0 < spanCost P := by unfold spanCost carry; positivity
  obtain ⟨q,n,b,a,l,f⟩ := axis_peaks hk hm hs hp hu bu bh
  let r : Fin 6 → ℝ := ![M+2*P*M,q 1,q 2-M,q 3-M,0,0]
  have h1 : k 0*(r 1-r 0) ≤ k 1*(r 2-r 1) := by
    change k 0*(q 1-(M+2*P*M)) ≤ k 1*(q 2-M-q 1)
    linarith only [a,mul_le_mul_of_nonneg_right w.ba mn]
  have h2 : k 2*(r 2-r 1) ≤ k 3*(r 3-r 2)+k 10*M := by
    change k 2*(q 2-M-q 1) ≤ k 3*(q 3-M-(q 2-M))+k 10*M
    linarith only [l]
  have h3 : k 4*(r 3-r 2) ≤ k 10*M := by
    change k 4*(q 3-M-(q 2-M)) ≤ k 10*M
    linarith only [f,mul_nonneg hm (n 3)]
  obtain ⟨x,y,z⟩ := cumulative_delay hk w r h1 h2 h3 (mul_nonneg (hk 10).le mn)
  simp [r] at x y z
  have b1 : |(u-v) 0+(u-v) 7| ≤ q 1 := by simpa [axisRow,offsetSix,six] using b u hu 1
  have b3 : |mobile (u-v)-Cut.total (u-v)| ≤ q 3 := by
    simpa [axisRow,offsetSix,six,Cut.total] using b u hu 3
  have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right o mn) sc.le
  unfold axisCost
  refine ⟨?_,?_,?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp b1,abs_le.mp (bh u hu),x,t,mn]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp b3,abs_le.mp (bu u hu),z,t,mn]
  have v2 : q 2 ≤ (2+2*P+spanCost P*P)*M := by linarith only [y,t]
  linarith only [mul_le_mul_of_nonneg_left b3 hm,f,mul_nonneg (hk 4).le (n 3),
    mul_le_mul_of_nonneg_right w.f (n 2),mul_le_mul_of_nonneg_right o mn,
    mul_le_mul_of_nonneg_left v2 p.le,mul_nonneg p.le mn]

#print axioms axis_scale
end
end GlobalEnvZ.Crossing.Net.SlowCore
