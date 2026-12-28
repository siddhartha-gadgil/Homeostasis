import NetSlowCoreAxisDrainPeak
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



theorem drain_flux (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hu : u ∈ S) (bd : ∀ z ∈ S, drainBind k*E*z 4 ≤ L) : k 7*u 5 ≤ L := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_apply 5).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => x t 5) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mx (mem t)
  have e := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dx 0) 5)
  rw [hx] at e
  simp [velocity,envz_field] at e
  have n := hs.nonneg z hz
  have t : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have p : z 3 ≤ E := by linarith only [t,n 0,n 1,n 2,n 5,n 7]
  have id : drainBind k*(k 6+k 7) = k 5*k 7 :=
    div_mul_cancel₀ _ (add_pos (hk 6) (hk 7)).ne'
  apply (mul_le_mul_of_nonneg_left (show u 5 ≤ z 5 from mx hu) (hk 7).le).trans
  apply le_trans _ (bd z hz)
  apply le_of_mul_le_mul_left _ (add_pos (hk 6) (hk 7))
  linarith only [congrArg (fun r => k 7*r) e,congrArg (fun r => r*E*z 4) id,
    mul_nonneg (mul_nonneg (hk 7).le hm) (n 5),
    mul_le_mul_of_nonneg_left p (mul_nonneg (mul_pos (hk 5) (hk 7)).le (n 4))]

theorem drain_sensor (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hd : Drain k d)
    (hs : Core k m E R S) (hu : u ∈ S) (low : 16*R ≤ Growth.Y k)
    (bd : ∀ z ∈ S, drainBind k*E*z 4 ≤ L) :
    d*u 0 ≤ drainCost k*(m*E+L) := by
  obtain ⟨z,hz,b,eq⟩ := drain_max hs hu 0 0
  simp only [zero_mul,add_zero] at b eq
  have a := drain_drift hk hm hd hs hz low
  have l : d*mobile z ≤ m*E+L := by
    linarith only [a,eq,drain_flux hk hm hs hz bd,
      mul_nonneg (hk 10).le (hs.nonneg z hz 7)]
  have t := (drain_bounds hk (hs.nonneg u hu)).1.trans
    (b.trans (drain_bounds hk (hs.nonneg z hz)).2.1)
  linarith only [mul_le_mul_of_nonneg_left t hd.pos.le,
    mul_le_mul_of_nonneg_left l (zero_le_one.trans (drain_cost hk))]

#print axioms drain_flux
#print axioms drain_sensor

end
end GlobalEnvZ.Crossing.Net.SlowCore
