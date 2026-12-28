import NetSlowCoreShiftStrict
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



def SafeRange (v u : Species) (T : ℝ) :=
  let z := u-v
  v 0 ≤ 6*(v 6+v 0/3+z 6) ∧ v 0 ≤ 6*(v 6+v 0/3+Cut.total z) ∧
    OutputRange (v 0/3) (T*v 0) v z

set_option maxHeartbeats 1500000 in
theorem safe_range (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (cap : ∀ z ∈ S, stock z ≤ T*v 0)
    (slow : 12*speed k E R*T ≤ k 10)
    (hu : u ∈ S) : SafeRange v u (1+2*T) := by
  obtain ⟨z,hz,mn⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous Cut.total by unfold Cut.total; fun_prop).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMin (fun t => Cut.total (x t)) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mn (mem t)
  have a (i : Fin 8) := hasDerivAt_pi.mp (dx 0) i
  have e := loc.hasDerivAt_eq_zero ((a 6).add (a 7))
  rw [hx] at e
  have f := hp.2 6
  have g := hp.2 7
  simp [velocity,envz_field] at e f g
  have h : (k 10+m)*(v 6+Cut.total (z-v)) =
      k 10*z 6+m*v 6+k 7*(z-v) 5 := by
    simp only [Cut.total,Pi.sub_apply]
    linarith only [e,f,g]
  have bd (w) (hw : w ∈ S) : mag5 (w-v) ≤ 2*T*v 0 := by
    linarith only [stock_mag (hs.nonneg w hw) (hs.nonneg v hv),cap w hw,cap v hv]
  have flux := c_peak hk hm hs hp (hs.totals v hv) bd hz
  rw [← abs_of_pos (hk 7),← abs_mul] at flux
  have lo : -(v 0/6) ≤ v 6+Cut.total (z-v) := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (hk 10) hm)
    linarith only [h,(abs_le.mp flux).1,mul_nonneg (hk 10).le (hs.nonneg z hz 6),
      mul_nonneg hm (hp.1 6).le,mul_nonneg hm (hp.1 0).le,
      mul_le_mul_of_nonneg_right slow (hp.1 0).le]
  have mu : Cut.total z ≤ Cut.total u := mn hu
  have n := hs.nonneg u hu
  have p := hp.1
  have c := cap u hu
  have r := cap v hv
  unfold stock mobile at c r
  simp only [SafeRange,OutputRange,mem_Ioc,Cut.total,Pi.sub_apply] at lo mu ⊢
  repeat' apply And.intro
  all_goals linarith only [lo,mu,n 0,n 1,n 2,n 6,n 7,p 0,p 1,p 2,p 6,p 7,c,r]

#print axioms safe_range

end
end GlobalEnvZ.Crossing.Net.SlowCore
