import NetSlowCoreBoundaryWindowLowInputBalancedTransfer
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


structure WeightedClock (k : Nine.Rates) (E R P T H : ℝ) : Prop extends Clock k P T where
  he : 0 < E
  hr : 0 < R
  unit : 1 ≤ H
  ratio : Sensor.ratio k ≤ H
  slow : 1000*T*SlowCore.speed k E R*H ≤ 1

theorem WeightedClock.base (w : WeightedClock k E R P T H) :
    1000*T*SlowCore.speed k E R ≤ 1 := by
  have t := mul_pos w.pt (speed_pos w.pos w.he w.hr)
  linarith only [w.slow,mul_le_mul_of_nonneg_left w.unit t.le]

theorem WeightedClock.weight (w : WeightedClock k E R P T H) :
    Cut.factor k ≤ 3*H := by
  have b : β k ≤ 1 := (div_le_one (add_pos (w.pos 9) (w.pos 10))).mpr (by linarith [w.pos 9])
  unfold Cut.factor
  linarith only [w.ratio,b,w.unit]

set_option maxHeartbeats 2000000 in
theorem weighted_closed (w : WeightedClock k E R P T H) (hy : Growth.Y k < R) :
    Cut.ClassGlobal k 0 E R := by
  have hk := w.pos
  have he := w.he
  have hr := w.hr
  obtain ⟨v,hp,tp⟩ := steady hk le_rfl he hr (fun _ => hy)
  apply Cut.class_global hk he hr le_rfl (fun _ => hy)
  intro S hs hw
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
      (show Continuous (fun z => mag5 (z-v)) by unfold mag5 SlowCore.size; fun_prop).continuousOn
    let M := mag5 (a-v)
    have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
    have tight : M ≤ 0 := by
      by_contra! pos
      have r := rest_core w.toClock hs hp tp bd pos.le w.base he hr
      have hb : (0:ℝ) = 0 → ∀ z ∈ insert v S, 0 < Critical.W k z := by
        intro _ z hz
        rcases hz with rfl|hz
        · obtain ⟨ra,ta,be,_⟩ := Critical.coeff hk
          have n := hp.1
          unfold Critical.W
          have := n 0
          have := n 1
          have := n 2
          have := n 4
          have := n 5
          have := n 7
          positivity
        exact hw rfl z hz
      have c := closed_reconstruct hk he hs (hw rfl) hp tp
        (fun z hz => full_sensor r he hb (mem_insert_of_mem _ hz)) ha
      have p := mul_pos (mul_pos w.pt (speed_pos hk he hr)) pos
      change mag5 (a-v) ≤ _ at c
      unfold M at *
      linarith only [c,mul_le_mul_of_nonneg_right w.weight p.le,
        mul_le_mul_of_nonneg_right w.slow pos.le,mul_le_mul_of_nonneg_right w.unit p.le,pos]
    have c := nonpos_of_mul_nonpos_right ((c_peak hk le_rfl hs hp tp bd hu).trans
      (mul_nonpos_of_nonneg_of_nonpos (speed_pos hk he hr).le tight)) (hk 7)
    have l := (bd u hu).trans tight
    obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
    unfold mag5 SlowCore.size at l
    have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
      (by unfold AllCapture.total; linarith only [l,c])
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
  exact fun a ha b hb => (eqv a ha).trans (eqv b hb).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted_closed
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
