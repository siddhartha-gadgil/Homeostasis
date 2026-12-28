import NetSlowCoreRapidBound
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


theorem rapid_pos (hk : ∀ i, 0 < k i) : 0 < rapidRate k := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h10 := hk 10
  unfold rapidRate
  positivity

theorem rapid_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (fast : 7*rapidRate k < m) (small : speed k E R ≤ 1) : Cut.ClassGlobal k m E R := by
  have pr := rapid_pos hk
  have pm : 0 < m := lt_trans (by positivity) fast
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk pm he hr
  have tp := Critical.equilibrium_totals pm _ hp.2
  apply Cut.class_global hk he hr pm.le (by intro e; linarith)
  intro S hs _
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z => mag5 (z-v)) by unfold mag5 size; fun_prop).continuousOn
    let M := mag5 (a-v)
    have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
    have mn : 0 ≤ M := mag_pos _
    have b : M ≤ 7*(rapidRate k*M/m) :=
      rapid_bound hk pm hs hp tp small bd mn (mul_div_cancel₀ _ pm.ne').ge ha
    have t : M ≤ 0 := by
      by_contra! pos
      rw [← mul_div_assoc] at b
      linarith only [(le_div_iff₀ pm).mp b,mul_lt_mul_of_pos_right fast pos]
    have h := (c_peak hk pm.le hs hp tp bd hu).trans
      (mul_nonpos_of_nonneg_of_nonpos (speed_pos hk he hr).le t)
    have c := nonpos_of_mul_nonpos_right h (hk 7)
    obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
    have l := (bd u hu).trans t
    unfold mag5 size at l
    have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
      (by unfold AllCapture.total; linarith only [l,c])
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
  exact fun u hu z hz => (eqv u hu).trans (eqv z hz).symm

#print axioms rapid_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
