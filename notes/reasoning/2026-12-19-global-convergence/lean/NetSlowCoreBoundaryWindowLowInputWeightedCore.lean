import NetSlowCoreBoundaryWindowLowInputWeightedRead
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c T P : ℝ}

set_option maxHeartbeats 1800000 in
theorem weighted_core (w : WeightedClock k E R P T H) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (h : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hv : v ∈ S) (hu : u ∈ S) : mag5 (u-v) ≤ 0 := by
  have hk := w.pos
  have tp := h.totals _ hv
  have l := w.slow
  unfold SlowCore.speed at l
  rw [mul_right_comm,mul_min_of_nonneg _ _ (by
    have := w.pt
    have := one_pos.trans_le w.unit
    positivity),min_le_iff] at l
  rcases l with j|q
  · obtain ⟨q,hq,mx⟩ := h.compact.exists_isMaxOn ⟨v,hv⟩
      (show Continuous (fun z : Species => |z 5-v 5|) by fun_prop).continuousOn
    obtain ⟨z,hz,lim,e⟩ := row_single h (funext hp.2) hq 5
    have bd (x) (hx : x ∈ S) : |x 5-v 5| ≤ |z 5-v 5| := le_trans (mx hx) lim
    have slow : 1000*T*(k 7*|z 5-v 5|)*H ≤ |z 5-v 5| := by
      linarith only [mul_le_mul_of_nonneg_right j (abs_nonneg (z 5-v 5))]
    have f := weighted_rest w hm mild h hp hv (mul_nonneg (hk 7).le (abs_nonneg _))
      (abs_nonneg _) slow (by
        intro x hx
        rw [abs_mul,abs_of_pos (hk 7)]
        exact mul_le_mul_of_nonneg_left (bd x hx) (hk 7).le)
    obtain ⟨a,b,r⟩ := weighted_read w hm mild f slow (abs_nonneg _)
    exact signed_stop r hz rfl e bd hu
  obtain ⟨x,hx,mx⟩ := h.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z => mag5 (z-v)) by unfold mag5 SlowCore.size; fun_prop).continuousOn
  let M := mag5 (x-v)
  have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
  apply (bd u hu).trans
  by_contra! mp
  have slow : 1000*T*(SlowCore.speed k E R*M)*H ≤ M := by
    linarith only [mul_le_mul_of_nonneg_right w.slow mp.le]
  have f := weighted_rest w hm mild h hp hv (mul_nonneg (speed_pos hk w.he w.hr).le mp.le)
    mp.le slow (by
      intro y hy
      rw [abs_mul,abs_of_pos (hk 7)]
      exact c_peak hk hm.le h hp tp bd hy)
  obtain ⟨a,b,r⟩ := weighted_read w hm mild f slow mp.le
  have test : 820*T*k 7*k 5*R ≤ k 6+k 7 := by
    rw [← mul_div_assoc,div_le_iff₀ (add_pos (hk 6) (hk 7))] at q
    have p := mul_pos (mul_pos w.pt (hk 7)) (mul_pos (hk 5) w.hr)
    linarith only [q,mul_le_mul_of_nonneg_left w.unit p.le,p,
      mul_pos (mul_pos (mul_pos w.pt (hk 7)) (mul_pos (hk 5) w.he)) (one_pos.trans_le w.unit)]
  have g : Bridge k m E R M a b S v := by
    refine ⟨hk,hm,h,hp,tp,mp,r.wa,r.target,r.wb,r.cancel,r.fac,bd,r.sensor,?_⟩
    intro y hy
    apply full_cross f w.he w.hr hm bd _ hy
    intro z hz
    exact test.trans (le_add_of_nonneg_right (mul_nonneg (hk 5).le (h.nonneg _ hz 4)))
  exact bridge_stop g hx rfl
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted_core
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
