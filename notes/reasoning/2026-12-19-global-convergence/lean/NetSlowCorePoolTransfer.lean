import NetSlowCorePoolGlobal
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


set_option maxHeartbeats 1200000 in
theorem pool_transfer (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (bx : ∀ z ∈ S, |mobile (z-v)| ≤ M)
    (bu : ∀ z ∈ S, |(z-v) 6+(z-v) 7| ≤ M) (hu : u ∈ S) :
    |(u-v) 5| ≤ M ∧ k 7*|(u-v) 5| ≤ speed k E R*M := by
  obtain ⟨z,hz,mx,e⟩ := row_single hs (funext hp.2) hu 5
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have r : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have eq : (k 6+k 7+m+k 5*(z 4+v 3))*(z-v) 5 =
      k 5*z 4*(-mobile (z-v))+k 5*v 3*(-((z-v) 6+(z-v) 7)) := by
    simp [vel,velocity,envz_field] at e
    simp only [mobile,Pi.sub_apply]
    linear_combination k 5*z 4*(a-b) + k 5*v 3*(r-s) - e
  have hn := hs.nonneg z hz
  have lim : z 4+v 3 ≤ R+E := by linarith [hn 5,hn 6,hn 7,hp.1 0,hp.1 1,hp.1 2,hp.1 5,hp.1 7]
  have cost := mul_nonneg (hk 5).le (add_nonneg (hn 4) (hp.1 3).le)
  have ex := add_pos (hk 6) (hk 7)
  have pos := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ex hm) cost
  have p := mul_nonneg (hk 5).le (hn 4)
  have q := (mul_pos (hk 5) (hp.1 3)).le
  have g := abs_add_le (k 5*z 4*(-mobile (z-v))) (k 5*v 3*(-((z-v) 6+(z-v) 7)))
  rw [← eq,abs_mul,abs_of_pos pos,abs_mul,abs_of_nonneg p,abs_neg,
    abs_mul,abs_of_nonneg q,abs_neg] at g
  have mn := (abs_nonneg _).trans (bx z hz)
  have j : (k 6+k 7+k 5*(z 4+v 3))*|(z-v) 5| ≤ k 5*(z 4+v 3)*M := by
    linarith only [g,mul_le_mul_of_nonneg_left (bx z hz) p,mul_le_mul_of_nonneg_left (bu z hz) q,
      mul_nonneg hm (abs_nonneg ((z-v) 5))]
  have bound : |(u-v) 5| ≤ M := by
    apply mx.trans
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg ex cost)
    linarith only [j,mul_nonneg ex.le mn]
  refine ⟨bound,?_⟩
  unfold speed
  rw [min_mul_of_nonneg _ _ mn]
  refine le_min (mul_le_mul_of_nonneg_left bound (hk 7).le) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ex]
  have t : (k 6+k 7)*|(u-v) 5| ≤ k 5*(R+E)*M := by
    linarith only [j,mul_nonneg cost (abs_nonneg ((z-v) 5)),mul_le_mul_of_nonneg_left mx ex.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim (hk 5).le) mn]
  linarith only [mul_le_mul_of_nonneg_left t (hk 7).le]

#print axioms pool_transfer

end
end GlobalEnvZ.Crossing.Net.SlowCore
