import NetSlowCorePeakPoint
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

set_option maxHeartbeats 1600000 in
theorem peak_drift (eq : velocity k m E R v = 0) (hs : Core k m E R S)
    (hu : u ∈ S) (p : ℝ) :
    ∃ z ∈ S, tiltedEnergy k p (u-v) ≤ tiltedEnergy k p (z-v) ∧
      decay k m p (z-v) =
        (k 10*response k (z-v)+weight3 k*p)*(k 7*(z-v) 5) := by
  have cont : Continuous (fun z => tiltedEnergy k p (z-v)) := by
    unfold tiltedEnergy chain mobile Cut.total; fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨z,hz,mx hu,?_⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => tiltedEnergy k p (x t-v)) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mx (mem t)
  have d : HasDerivAt (fun t => x t-v) (vel k m E R z v) 0 := by
    have a := (dx 0).sub_const v
    rw [hx] at a
    simpa only [vel,eq,sub_zero] using a
  have ch := chain_deriv d (by rw [hx])
  have a (i : Fin 8) := hasDerivAt_pi.mp d i
  have f := loc.hasDerivAt_eq_zero ((ch.const_mul (k 10)).add
    (((a 6).add (a 7)).const_mul (weight3 k*p)))
  have g : vel k m E R z v 6+vel k m E R z v 7 =
      k 7*(z-v) 5-k 10*(z-v) 7-m*Cut.total (z-v) := by
    simp [vel,velocity,envz_field,Cut.total]
    ring
  rw [g] at f
  unfold decay weight3
  unfold weight3 at f
  linarith only [f]

theorem point_drift (hk : ∀ i, 0 < k i) (pm : 0 < M) (pp : 0 < p)
    (fl : k 7*|u 5| ≤ ε*M)
    (eq : decay k m (p*M) u = (k 10*response k u+weight3 k*(p*M))*(k 7*u 5)) :
    decay k m p (point5 M u) ≤ (k 10*|response k (point5 M u)|+weight3 k*p)*ε := by
  have pw : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  have h7 := hk 7
  have h10 := hk 10
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos pm)
  rw [point_decay pm,eq,point_response,abs_div,abs_of_pos pm]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul (k 7),abs_of_pos h7]
  apply le_trans (mul_le_mul (abs_add_le _ _) fl (by positivity) (by positivity))
  rw [abs_mul,abs_mul (weight3 k),abs_of_pos h10,abs_of_pos pw,abs_of_pos (mul_pos pp pm)]
  apply le_of_eq
  field_simp


#print axioms peak_drift

theorem peak_obstruction (hk : ∀ i, 0 < k i) (pd : 0 < d) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ {m E R : ℝ} {S : Set Species} {v u : Species} {M p : ℝ},
      m ∈ Icc 0 B → p ∈ Icc d 2 → 0 < M → speed j E R ≤ ε →
      Growth.PositiveSteady j m E R v → envzCons v = ![E,R] → Core j m E R S →
      u ∈ S → mag5 (u-v) = M → (∀ z ∈ S, mag5 (z-v) ≤ M) →
      (∀ z ∈ S, cornerOK p ε (point5 M (z-v))) → False := by
  obtain ⟨ε,pe,one,gap⟩ := peak_gap hk pd B
  refine ⟨ε,pe,one,?_⟩
  intro j hj eq m E R S v u M p hm hp pm slow steady tp hs hu mag bd ok
  obtain ⟨z,hz,mx,dec⟩ := peak_drift (funext steady.2) hs hu (p*M)
  apply gap m hm p hp _ (point_mem pm (bd z hz)) _ (point_mem pm (bd u hu))
  rw [← peak_seven k,← eq,peak_seven]
  refine ⟨ok z hz,ok u hu,point_mag pm mag,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos pm)
    rw [point_energy pm,point_energy pm]
    exact mx
  exact point_drift hj pm (pd.trans_le hp.1)
    ((c_peak hj hm.1 hs steady tp bd hz).trans (mul_le_mul_of_nonneg_right slow pm.le)) dec

#print axioms peak_obstruction

end
end GlobalEnvZ.Crossing.Net.SlowCore
