import NetSlowCorePeakScalar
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


set_option maxHeartbeats 1000000 in
theorem clip_rows (hk : ∀ i, 0 < k i) (pm : 0 < M) (pe : 0 < ε)
    (hp : 0 < v 0) (hy : 0 ≤ v 6) (na : 0 ≤ u 0) (ny : 0 ≤ u 6)
    (bd : mag5 (u-v) ≤ M) (gap : |prodGap k u v| ≤ linearCost k m*M)
    (big : 6*(linearCost k m+k 8*v 6) ≤ ε*(k 8*v 0)) :
    let z := point5 M (u-v)
    let p := min 2 (v 0/M)
    0 ≤ z 0+p ∧ -(ε/2) ≤ z 6 ∧ (z 0+p)*z 6 ≤ ε := by
  intro z p
  have h8 := hk 8
  have l : 0 ≤ linearCost k m := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans gap) pm
  have e : k 8*v 0+k 8*M*z 0 = k 8*u 0 := by
    simp [z,point5]
    field_simp
    ring
  have f : k 8*M*z 6 = k 8*(u 6-v 6) := by
    simp [z,point5]
    field_simp
  have a := (mag_rows _ bd).1
  have r : k 8*v 0/(k 8*M) = v 0/M := by field_simp
  have b : |z 0| ≤ 1 := by
    change |(u-v) 0/M| ≤ 1
    rw [abs_div,abs_of_pos pm,div_le_iff₀ pm,one_mul]
    exact a
  have h : |(k 8*v 0+k 8*M*z 0)*z 6| ≤ linearCost k m+k 8*v 6 := by
    rw [e]
    apply le_of_mul_le_mul_right _ pm
    rw [← abs_of_pos pm,← abs_mul,abs_of_pos pm]
    have g : k 8*u 0*z 6*M = prodGap k u v-k 8*v 6*(u-v) 0 := by
      simp [z,point5,prodGap]
      field_simp
      ring
    rw [g]
    apply (abs_sub _ _).trans
    rw [abs_mul (k 8*v 6),abs_of_nonneg (mul_nonneg h8.le hy),add_mul]
    exact add_le_add gap (mul_le_mul_of_nonneg_left a (mul_nonneg h8.le hy))
  have g := clip_scalar (mul_pos h8 pm) (mul_pos h8 hp) pe big b
    (by rw [e]; exact mul_nonneg h8.le na)
    (Y := z 6) (by rw [f]; linarith only [l,mul_nonneg h8.le ny]) h
  rw [r] at g
  exact g

#print axioms clip_rows

theorem clip_pool (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (pm : 0 < M) (pe : 0 < ε) (slow : speed k E R ≤ k 10*ε/2)
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M)
    (free : ∀ z ∈ S, -(ε/2) ≤ (z-v) 6/M)
    (hu : u ∈ S) : -ε ≤ Cut.total (point5 M (u-v)) := by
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
  have h : (k 10+m)*Cut.total (z-v) = k 10*(z-v) 6+k 7*(z-v) 5 := by
    simp only [Cut.total,Pi.sub_apply]
    linarith only [e,f,g]
  have r := (c_peak hk hm hs hp tp bd hz).trans (mul_le_mul_of_nonneg_right slow pm.le)
  rw [← abs_of_pos (hk 7),← abs_mul] at r
  have c : Cut.total (z-v) ≤ Cut.total (u-v) := by
    have d : Cut.total z ≤ Cut.total u := mn hu
    simp only [Cut.total,Pi.sub_apply] at d ⊢
    linarith only [d]
  rw [show Cut.total (point5 M (u-v)) = Cut.total (u-v)/M by simp [Cut.total,point5,add_div] ]
  apply (le_div_iff₀ pm).mpr
  apply le_trans _ c
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (hk 10) hm)
  linarith only [h,(abs_le.mp r).1,mul_le_mul_of_nonneg_left
    ((le_div_iff₀ pm).mp (free z hz)) (hk 10).le,show 0 ≤ m*ε*M by positivity]

#print axioms clip_pool

end
end GlobalEnvZ.Crossing.Net.SlowCore
