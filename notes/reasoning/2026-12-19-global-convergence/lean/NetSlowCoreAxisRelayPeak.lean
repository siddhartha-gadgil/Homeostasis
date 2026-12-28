import NetSlowCoreAxisRelay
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



set_option maxHeartbeats 3000000 in
theorem relay_peak (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H) :
    let l := k 2*k 4/(k 3+k 4)
    ∃ t z a : ℝ, |Cut.total (u-v)-mobile (u-v)| ≤ t ∧
    (k 3+k 4)*(t-z)+m*t ≤ k 10*H ∧
    l*(z-U) ≤ k 1*(a-z)+k 2*k 3/(k 3+k 4)*(t-z)+k 10*H ∧
    k 0*(a-z) ≤ (k 10+k 0*l/k 1)*H := by
  choose y hy eq bd using relay_coordinate hs hp hu
  let q i := |relay k (y i-v) i|
  let c i := sg (relay k (y i-v) i)
  have hit (i) : c i*relay k (y i-v) i = q i := AllCapture.hit _
  have top (i j) : c i*relay k (y i-v) j ≤ q j :=
    (AllCapture.under _ _).trans (bd j _ (hy i))
  have h (i) : c i*(-(y i-v) 7) ≤ H := by
    apply (AllCapture.under _ _).trans
    rw [abs_neg]
    exact bh _ (hy i)
  have a (i) : c i*Cut.total (y i-v) ≤ U := (AllCapture.under _ _).trans (bu _ (hy i))
  have mn (i) : 0 ≤ m*q i := mul_nonneg hm (abs_nonneg _)
  have s := add_pos (hk 3) (hk 4)
  have A := hk 0
  have B := hk 1
  have C := hk 2
  have D := hk 3
  have F := hk 4
  have O := hk 10
  let l := k 2*k 4/(k 3+k 4)
  have pl : 0 < l := by unfold l; positivity
  refine ⟨q 0,q 1,q 2,bd 0 u hu,?_,?_,?_⟩
  · have e := (relay_rows hk m E R (y 0) v).1
    rw [eq 0] at e
    have n := mn 0
    rw [← hit 0] at n ⊢
    linarith only [congrArg (fun r => c 0*r) e,n,
      mul_le_mul_of_nonneg_left (h 0) O.le,mul_le_mul_of_nonneg_left (top 0 1) s.le]
  · have e := (relay_rows hk m E R (y 1) v).2.1
    rw [eq 1] at e
    have n := mn 1
    rw [← hit 1] at n ⊢
    linarith only [congrArg (fun r => c 1*r) e,n,
      mul_le_mul_of_nonneg_left (h 1) O.le,mul_le_mul_of_nonneg_left (top 1 2) B.le,
      mul_le_mul_of_nonneg_left (a 1) pl.le,
      mul_le_mul_of_nonneg_left (top 1 0) (by positivity : 0 ≤ k 2*k 3/(k 3+k 4))]
  · have e := (relay_rows hk m E R (y 2) v).2.2
    rw [eq 2] at e
    have n := mn 2
    rw [← hit 2] at n ⊢
    linarith only [congrArg (fun r => c 2*r) e,n,mul_le_mul_of_nonneg_left (top 2 1) A.le,
      mul_le_mul_of_nonneg_left (h 2) (by positivity : 0 ≤ k 10+k 0*l/k 1)]

#print axioms relay_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
