import NetSlowCoreThinSupply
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



def netTransfer (k : Nine.Rates) (z : Species) := k 5*z 3*z 4-k 6*z 5

set_option maxHeartbeats 1100000 in
theorem net_extremum (hs : Core k m E R S) (hu : u ∈ S)
    (ext : IsMaxOn (netTransfer k) S u ∨ IsMinOn (netTransfer k) S u) :
    k 5*u 4*(k 4*u 2-netTransfer k u)+
    k 5*u 3*(k 10*u 7+m*(Cut.total u+u 5)-netTransfer k u)+
    k 6*(k 7*u 5-netTransfer k u)-m*netTransfer k u = 0 := by
  obtain ⟨x,hx,mem,dx⟩ := hs.lift u hu
  have a (i : Fin 8) := hasDerivAt_pi.mp (dx 0) i
  have der := (((a 3).const_mul (k 5)).mul (a 4)).sub ((a 5).const_mul (k 6))
  have loc : IsLocalExtr (fun t => netTransfer k (x t)) 0 := by
    rcases ext with h|h
    · right
      exact Eventually.of_forall fun t => by dsimp; rw [hx]; exact h (mem t)
    left
    exact Eventually.of_forall fun t => by dsimp; rw [hx]; exact h (mem t)
  have e := loc.hasDerivAt_eq_zero der
  rw [hx] at e
  have r : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  simp [velocity,envz_field] at e
  unfold netTransfer Cut.total
  linear_combination e + k 5*u 3*m*r

theorem net_nonneg (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hu : u ∈ S) : 0 ≤ netTransfer k u := by
  obtain ⟨z,hz,mn⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous (netTransfer k) by unfold netTransfer; fun_prop).continuousOn
  apply le_trans _ (mn hu)
  by_contra! bad
  have e := net_extremum hs hz (.inr mn)
  have n := hs.nonneg z hz
  have a := sub_pos_of_lt (bad.trans_le (mul_nonneg (hk 4).le (n 2)))
  have b := sub_pos_of_lt (bad.trans_le (add_nonneg (mul_nonneg (hk 10).le (n 7))
    (mul_nonneg hm (add_nonneg (add_nonneg (n 6) (n 7)) (n 5)))))
  have c := sub_pos_of_lt (bad.trans_le (mul_nonneg (hk 7).le (n 5)))
  unfold Cut.total at e
  linarith only [e,mul_nonneg (mul_nonneg (hk 5).le (n 4)) a.le,
    mul_nonneg (mul_nonneg (hk 5).le (n 3)) b.le,mul_pos (hk 6) c,
    mul_nonpos_of_nonneg_of_nonpos hm bad.le]

#print axioms net_nonneg

end
end GlobalEnvZ.Crossing.Net.SlowCore
