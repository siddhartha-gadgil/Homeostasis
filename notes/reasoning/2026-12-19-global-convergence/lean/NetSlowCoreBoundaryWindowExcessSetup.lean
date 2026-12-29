import NetSlowCoreBoundaryWindowFastGlobal
import LeanTheory.Design.EnvZDrivenBalanced
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Excess
variable {q M : ℝ}

structure Hyp (k : Nine.Rates) (E R q : ℝ) : Prop where
  sensor : 0 < E
  reserve : Growth.Y k + 6*E ≤ R
  capture : 40*q ≤ k 5*(R-Growth.Y k)
  kinetic : ∃ e, Fast.Regime k e e q

theorem Hyp.hk (h : Hyp k E R q) : ∀ i, 0 < k i := h.kinetic.choose_spec.pos
theorem Hyp.pq (h : Hyp k E R q) : 0 < q := h.kinetic.choose_spec.scale

theorem stock (h : Hyp k E R q) (hm : 0 ≤ m) (c : Core k m E R S)
    (st : m = 0 → ∀ w ∈ S, 0 < Critical.W k w) (hu : u ∈ S) :
    3*E ≤ u 4 ∧ 25*q ≤ k 5*u 4 := by
  have hk := h.hk
  have pos := (Critical.coeff hk).2.2.1
  have r := Window.reserve hk h.sensor hm c st pos le_rfl (Growth.Y_pos hk).le le_rfl hu
  have t : 0 ≤ 1-τ k := by
    rw [sub_nonneg,τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  have b : β k ≤ 1 := by
    rw [β,div_le_one (add_pos (hk 9) (hk 10))]
    linarith [hk 9]
  have low : 5*(R-Growth.Y k) ≤ 8*u 4 := by
    linarith only [r,h.reserve,h.sensor,c.nonneg u hu 3,mul_nonneg t (c.nonneg u hu 2),
      mul_le_mul_of_nonneg_right b h.sensor.le,
      mul_le_mul_of_nonneg_right (Fast.branch h.kinetic.choose_spec).1 h.sensor.le]
  constructor
  · linarith only [low,h.reserve,h.sensor]
  linarith only [h.capture,mul_le_mul_of_nonneg_left low (hk 5).le]

theorem donor (h : Hyp k E R q) (hm : 0 ≤ m) (c : Core k m E R S)
    (st : m = 0 → ∀ w ∈ S, 0 < Critical.W k w) (hu : u ∈ S) : 20*u 3 ≤ E := by
  obtain ⟨w,hw,mx,eq⟩ := component_peak 3 c hu
  have e : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (c.totals w hw) 0
  have n := c.nonneg w hw
  have z := h.kinetic.choose_spec
  simp [velocity,envz_field] at eq
  apply le_of_mul_le_mul_left _ h.pq
  linarith only [eq,mul_nonneg hm (n 3),mul_le_mul_of_nonneg_right z.phos (n 2),
    mul_le_mul_of_nonneg_right z.off (n 5),mul_le_mul_of_nonneg_left (mx u hu) h.pq.le,
    mul_le_mul_of_nonneg_right (stock h hm c st hw).2 (n 3),
    mul_le_mul_of_nonneg_left (show w 2+w 5 ≤ E by linarith only [e,n 0,n 1,n 3,n 7]) h.pq.le,
    mul_nonneg h.pq.le (n 3)]

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.donor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
