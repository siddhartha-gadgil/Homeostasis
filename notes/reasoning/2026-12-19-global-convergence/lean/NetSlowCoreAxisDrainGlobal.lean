import NetSlowCoreAxisDrainCap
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



theorem drain_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hd : Drain k d) (low : 16*R ≤ Growth.Y k)
    (small : 2*centerGain k m*drainFactor k*(E+2*R) < d) : Cut.ClassGlobal k m E R := by
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm.le (fun e => (hm.ne' e).elim)
  apply Cut.class_global hk he hr hm.le (fun e => (hm.ne' e).elim)
  intro S hs _
  let H := m*(E+2*R)/d
  have eq : d*H = m*(E+2*R) := mul_div_cancel₀ _ hd.pos.ne'
  have cap (z) (hz : z ∈ S) := drain_cap hk hm.le he hr hd hs hz low eq
  apply center_collapse hk hm hs hp tp cap
  have n := hp.1
  have t : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have y : 2*v 6 ≤ Growth.Y k := by linarith only [t,n 4,n 5,n 7,hr,low]
  have gain : 2*centerGain k m*drainFactor k*H < m := by
    apply lt_of_mul_lt_mul_left _ hd.pos.le
    linarith only [mul_lt_mul_of_pos_right small hm,
      congrArg (fun x => 2*centerGain k m*drainFactor k*x) eq]
  linarith only [mul_lt_mul_of_pos_right gain (Growth.Y_pos hk),mul_le_mul_of_nonneg_left y hm.le]

#print axioms drain_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
