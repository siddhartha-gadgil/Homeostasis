import NetSlowCoreAxisRegulator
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
theorem floor_flux (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hd : Drain k d)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (low : 16*v 6 ≤ Growth.Y k) (free : E+R ≤ 4*v 4)
    (fast : 4*d ≤ speed k E R) (slow : 2*m ≤ d) :
    d*E ≤ 8*(k 7*v 5) := by
  have hs : Core k m E R {v} := by
    refine ⟨isCompact_singleton,by simpa,?_,?_⟩
    · rintro z (rfl : z = v) i
      exact (hp.1 i).le
    rintro z (rfl : z = v)
    refine ⟨fun _ => z,rfl,fun _ => rfl,?_⟩
    intro t
    rw [show velocity k m E R z = 0 from funext hp.2]
    exact hasDerivAt_const _ _
  have cap := drain_local hk hm hd hs (show v ∈ ({v} : Set Species) from rfl) low
  rw [show velocity k m E R v = 0 from funext hp.2] at cap
  simp only [drainPool,Pi.zero_apply,mul_zero,add_zero,zero_add] at cap
  have n := hp.1
  have j := hp.2 5
  simp [envz_field] at j
  have f := fast.trans (min_le_right _ _)
  have l := add_pos (hk 6) (hk 7)
  have r : d*(k 6+k 7) ≤ k 5*v 4*k 7 := by
    rw [le_div_iff₀ l] at f
    linarith only [f,mul_le_mul_of_nonneg_left free (mul_pos (hk 5) (hk 7)).le]
  have a : d*v 3 ≤ 2*(k 7*v 5) := by
    apply le_of_mul_le_mul_left _ l
    have sm : m ≤ k 6+k 7 := by linarith only [hk 6,hd.cat,slow,hm]
    linarith only [mul_le_mul_of_nonneg_right r (n 3).le,congrArg (fun x => k 7*x) j,
      mul_le_mul_of_nonneg_right sm (mul_pos (hk 7) (n 5)).le]
  have b : mobile v+v 3+v 5 = E := by
    have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
    unfold mobile
    linarith only [e]
  have p : 0 < E := by rw [← b]; unfold mobile; linarith only [n 0,n 1,n 2,n 3,n 5,n 7]
  linarith only [cap,mul_pos (hk 10) (n 7),a,congrArg (fun x => d*x) b,
    mul_le_mul_of_nonneg_right hd.cat (n 5).le,mul_le_mul_of_nonneg_right slow p.le,
    mul_pos (hk 7) (n 5)]

#print axioms floor_flux

end
end GlobalEnvZ.Crossing.Net.SlowCore
