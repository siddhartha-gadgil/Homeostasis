import NetSlowCorePeakRows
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


set_option maxHeartbeats 1400000 in
theorem peak_collapse (hk : ∀ i, 0 < k i) (pd : 0 < d) (two : d ≤ 2) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ {m E R : ℝ} {S : Set Species} {v : Species},
      m ∈ Icc 0 B → speed j E R ≤ ε → Growth.PositiveSteady j m E R v →
      envzCons v = ![E,R] → Core j m E R S →
      6*(linearCost j m+j 8*v 6) ≤ ε*(j 8*v 0) →
      (∀ z ∈ S, d*mag5 (z-v) ≤ v 0) → S.Subsingleton := by
  obtain ⟨ε,pe,one,run⟩ := peak_obstruction hk pd B
  have pt := hk 10
  refine ⟨min ε (k 10*ε/2),by positivity,?_⟩
  intro j hj eq m E R S v hm slow hp tp hs big range
  have hi : j 10 = k 10 := congrFun eq 10
  have sp := slow.trans (min_le_left _ _)
  have s2 : speed j E R ≤ j 10*ε/2 := by rw [hi]; exact slow.trans (min_le_right _ _)
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z => mag5 (z-v)) by unfold mag5 size; fun_prop).continuousOn
    let M := mag5 (a-v)
    have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
    rcases (mag_pos (a-v)).eq_or_lt with e|pm
    · have zero : M = 0 := e.symm
      have h5 := c_peak hj hm.1 hs hp tp bd hu
      have t := bd u hu
      rw [zero,mul_zero] at h5
      rw [zero] at t
      have c := nonpos_of_mul_nonpos_right h5 (hj 7)
      obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
      unfold mag5 size at t
      have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
        (by unfold AllCapture.total; linarith only [t,c])
      ext i
      exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
    exfalso
    have b := big.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos (hj 8) (hp.1 0)).le)
    have rows (z) (hz : z ∈ S) := clip_rows hj pm pe (hp.1 0) (hp.1 6).le
      (hs.nonneg _ hz 0) (hs.nonneg _ hz 6) (bd z hz)
      (product_range hj hm.1 hs hp tp bd (sp.trans one) hz) b
    have lo := le_min two ((le_div_iff₀ pm).mpr (range a ha))
    apply run j hj eq hm ⟨lo,min_le_left _ _⟩ pm sp hp tp hs ha rfl bd
    intro z hz
    obtain ⟨f,y,r⟩ := rows z hz
    exact ⟨f,by linarith only [pe,y],clip_pool hj hm.1 hs hp tp pm pe s2 bd
      (fun w hw => (rows w hw).2.1) hz,r⟩
  exact fun u hu z hz => (eqv u hu).trans (eqv z hz).symm

#print axioms peak_collapse

end
end GlobalEnvZ.Crossing.Net.SlowCore
