import NetSlowCoreAxisRelayLoop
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



set_option maxHeartbeats 2000000 in
theorem relay_removal (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (small : k 8*(E+v 6*axisCost P) ≤ a*(k 9+k 10+m))
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M) (bh : ∀ z ∈ S, |(z-v) 7| ≤ M) :
    |(u-v) 7| ≤ a*M := by
  obtain ⟨z,hz,bd,eq⟩ := row_single hs (funext hp.2) hu 7
  apply bd.trans
  have e : (k 9+k 10+m+k 8*z 0)*(z-v) 7 =
      k 8*z 0*Cut.total (z-v)+k 8*v 6*(z-v) 0 := by
    simp [vel,velocity,envz_field] at eq
    simp [Cut.total]
    linarith only [eq]
  have n := hs.nonneg z hz
  have t : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have q : z 0 ≤ E := by linarith only [t,n 1,n 2,n 3,n 5,n 7]
  have p := mul_nonneg (hk 8).le (n 0)
  have r := mul_pos (hk 8) (hp.1 6)
  have l := add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm
  have b := (congrArg abs e).le.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg l p),abs_mul,abs_of_nonneg p,
    abs_mul (k 8*v 6),abs_of_pos r] at b
  have mn := (abs_nonneg _).trans (bu z hz)
  apply le_of_mul_le_mul_left _ l
  linarith only [b,mul_nonneg p (abs_nonneg ((z-v) 7)),
    mul_le_mul_of_nonneg_left (bu z hz) p,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (hk 8).le) mn,
    mul_le_mul_of_nonneg_left (axis_scale hk hm hs hp hz w o bu bh).1 r.le,
    mul_le_mul_of_nonneg_right small mn]

#print axioms relay_removal

end
end GlobalEnvZ.Crossing.Net.SlowCore
