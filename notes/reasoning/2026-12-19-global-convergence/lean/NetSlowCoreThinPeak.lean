import NetSlowCoreThinNet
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



theorem net_delivery (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hu : u ∈ S)
    (bound : ∀ z ∈ S, netTransfer k z ≤ L) : (k 7+m)*u 5 ≤ L := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_apply 5).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => x t 5) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mx (mem t)
  have e := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dx 0) 5)
  rw [hx] at e
  have h := bound z hz
  simp [velocity,envz_field] at e
  unfold netTransfer at h
  apply (mul_le_mul_of_nonneg_left (show u 5 ≤ z 5 from mx hu)
    (add_nonneg (hk 7).le hm)).trans
  linarith only [e,h]

set_option maxHeartbeats 1300000 in
theorem net_upper (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S) :
    netTransfer k u ≤ thinCost k m Q := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (netTransfer k) by unfold netTransfer; fun_prop).continuousOn
  apply le_trans (mx hu)
  by_contra! bad
  have e := net_extremum hs hz (.inl mx)
  have n := hs.nonneg z hz
  have j := net_delivery hk hm hs hz (L := netTransfer k z) (fun _ h => mx h)
  obtain ⟨a,b⟩ := thin_inputs hk hm hs cap hz
  have pos := (mul_nonneg (hk 4).le (n 2)).trans_lt (a.trans_lt bad)
  have r : 0 < z 4 := by
    by_contra! h
    unfold netTransfer at pos
    linarith only [pos,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (n 3)) h,
      mul_nonneg (hk 6).le (n 5)]
  have c : k 7*z 5-netTransfer k z ≤ 0 := by linarith only [j,mul_nonneg hm (n 5)]
  linarith only [e,mul_neg_of_pos_of_neg (mul_pos (hk 5) r) (sub_neg.mpr (a.trans_lt bad)),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (n 3)) (sub_nonpos.mpr (b.trans bad.le)),
    mul_nonpos_of_nonneg_of_nonpos (hk 6).le c,mul_nonneg hm pos.le]

theorem thin_delivery (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (cap : ∀ z ∈ S, mobile z ≤ Q) (hu : u ∈ S) :
    (k 7+m)*u 5 ≤ thinCost k m Q :=
  net_delivery hk hm hs hu (fun _ h => net_upper hk hm hs cap h)

#print axioms net_upper
#print axioms thin_delivery

end
end GlobalEnvZ.Crossing.Net.SlowCore
