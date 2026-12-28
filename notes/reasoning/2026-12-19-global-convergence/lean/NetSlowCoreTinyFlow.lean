import NetSlowCoreStockCompare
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

theorem small_flow_bound (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (pl : 0 < L) (st : k 8*stock v ≤ L)
    (small : speed k E R ≤ q) (flow : k 8*(k 7*v 5) ≤ q) :
    (∀ S, Core k m E R S → ∀ z ∈ S, k 7*z 5 ≤ (1+L)*q/k 8) ∧
    k 8*capacity k E R ≤ 4*(q+k 8*(m*E))+2*q*L := by
  have h8 := hk 8
  have b := mul_le_mul_of_nonneg_left st (speed_pos hk he hr).le
  have c := mul_le_mul_of_nonneg_right small pl.le
  constructor
  · intro S hs z hz
    apply (le_div_iff₀ h8).mpr
    linarith only [b,c,flow,mul_le_mul_of_nonneg_left
      (flux_peak hk hm he hr le_rfl hv eq hs hz) h8.le]
  linarith only [b,c,flow,mul_le_mul_of_nonneg_left (capacity_compare hk he hr hm hv eq) h8.le]

theorem tiny_flow (hk : ∀ i, 0 < k i) (pl : 0 < L) :
    ∃ q : ℝ, 0 < q ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      ∀ v ∈ pool E R, velocity j m E R v = 0 → j 8*stock v ≤ L →
      j 8*(j 7*v 5) ≤ q → speed j E R ≤ q → Cut.ClassGlobal j m E R := by
  obtain ⟨δ,B,pδ,pb,high⟩ := actual_scale hk (add_pos zero_lt_one pl)
  obtain ⟨σ,ps,low⟩ := flux_global hk
  let T := 4*(1+B)+2*L
  have pt : 0 < T := by unfold T; positivity
  let q := min (δ/2) (min (σ/2) (σ/2/T))
  have pq : 0 < q := by unfold q; positivity
  have a : q < δ := (min_le_left _ _).trans_lt (half_lt_self pδ)
  have b : q < σ := (le_trans (min_le_right _ _) (min_le_left _ _)).trans_lt (half_lt_self ps)
  have c : q*T ≤ σ/2 := (le_div_iff₀ pt).mp (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨q,pq,?_⟩
  intro j hj eq E R m he hr hm hy v hv steady st flow small
  have h8 := hj 8
  obtain ⟨fl,cap⟩ := small_flow_bound hj he hr hm hv steady pl st small flow
  by_contra fail
  have syn := high j hj eq E R m he hr hm q small _ (by positivity) fl
    (mul_div_cancel₀ _ h8.ne').le a fail
  apply fail
  apply low j hj eq E R m he hr hm hy (small.trans_lt b)
  unfold T at c
  linarith only [cap,syn,c,ps]

#print axioms tiny_flow

end
end GlobalEnvZ.Crossing.Net.SlowCore
