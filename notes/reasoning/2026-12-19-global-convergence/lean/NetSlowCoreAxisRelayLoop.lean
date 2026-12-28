import NetSlowCoreAxisRelayReturn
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



set_option maxHeartbeats 2200000 in
theorem relay_loop (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H)
    (gain : ∀ z ∈ S, |Cut.total (z-v)-mobile (z-v)| ≤ U+C*H)
    (hit : |Cut.total (u-v)| = U) (eq : Cut.total (vel k m E R u v) = 0) :
    ∃ r ∈ Set.Icc (0 : ℝ) R, let l := k 6+m+k 5*v 3+k 5*r; (l*m+k 7*(m+k 5*v 3))*U ≤
                                (l*k 10+k 7*(k 5*r*C+k 10))*H := by
  obtain ⟨z,hz,bd,ez⟩ := row_single hs (funext hp.2) hu 4
  have ret := relay_return hk hs tp hz ez (bu z hz) (bh z hz) (gain z hz)
  have r : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have e : (m+k 7)*Cut.total (u-v) = k 7*(-(u-v) 4)+k 10*(-(u-v) 7) := by
    simp [Cut.total,vel,velocity,envz_field] at eq
    simp only [Cut.total,Pi.sub_apply]
    linear_combination -eq + k 7*(r-s)
  let c := sg (Cut.total (u-v))
  have h : c*(-(u-v) 7) ≤ H := by
    apply (AllCapture.under _ _).trans
    rw [abs_neg]
    exact bh u hu
  have d : c*(-(u-v) 4) ≤ |(z-v) 4| := by
    apply (AllCapture.under _ _).trans
    rwa [abs_neg]
  have low : m*U ≤ k 7*(|(z-v) 4|-U)+k 10*H := by
    rw [← hit,← show c*Cut.total (u-v) = _ from AllCapture.hit _]
    linarith only [congrArg (fun x => c*x) e,mul_le_mul_of_nonneg_left h (hk 10).le,
      mul_le_mul_of_nonneg_left d (hk 7).le]
  have n := hs.nonneg z hz 4
  refine ⟨z 4,⟨n,(regulator_cap hs hz).1⟩,?_⟩
  have l := add_nonneg (add_nonneg (add_nonneg (hk 6).le hm)
    (mul_pos (hk 5) (hp.1 3)).le) (mul_nonneg (hk 5).le n)
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left low l,mul_le_mul_of_nonneg_left ret (hk 7).le]

#print axioms relay_loop

end
end GlobalEnvZ.Crossing.Net.SlowCore
