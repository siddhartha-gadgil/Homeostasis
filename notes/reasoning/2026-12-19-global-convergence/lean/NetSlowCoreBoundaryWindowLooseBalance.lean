import NetSlowCoreBoundaryWindowLooseDistance
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Loose
open Excess
variable {q e M : ℝ} {w : Six}

theorem controlled (h : Data k m E R q S v) (box : Bounds S v w M)
    (hu : u ∈ S) : |coord (u-v) 2| ≤ 96*M := by
  have c := h.core
  have r := h.ref
  have hm := h.hm
  have mn := box.pos.le
  have bal : Balance k m E R S v := by
    rcases hm.eq_or_lt with e|e
    · subst m
      exact closed h.kin.choose_spec.common h.he c (h.stock rfl) r
    exact growing h.kin.choose_spec.common e c r
  obtain ⟨δ,a,b,g,n,pd,pa,pb,pg,pn,dd,ba,dr⟩ := bal
  obtain ⟨z,hz,eq,peak⟩ := form_peak c hu v δ a b g n
  obtain ⟨A,B,ha,hb,hp,_,_,d⟩ := dr z hz
  rw [eq] at d
  have hold' := removal h box hz
  have stat : |coord (z-v) 2| ≤ 28*M := by
    have e : (A+B+m)*coord (z-v) 2 = A*coord (z-v) 0+B*(coord (z-v) 1-(z 7-v 7)) := by
      rw [output r.tv (c.totals z hz)] at d
      simp [coord] at d ⊢
      linarith only [d]
    have lim := (abs_sub _ _).trans (add_le_add (box.small hz box.second) hold')
    have f := box.small hz box.first
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left f ha,mul_le_mul_of_nonneg_left lim hb,
      mul_nonneg ha mn,mul_nonneg hm mn]
  have j := abs_le.mp (distance box hu r.tv (c.totals u hu)
    (removal h box hu) pd pa pb pg pn dd ba)
  have l := abs_le.mp (distance box hz r.tv (c.totals z hz) hold' pd pa pb pg pn dd ba)
  have f : |form δ a b g n z-form δ a b g n v| ≤ 62*M := by
    rw [abs_le]
    constructor <;> linarith only [l,abs_le.mp stat]
  rw [abs_le]
  constructor <;> linarith only [j,abs_le.mp (peak.trans f)]


end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.controlled
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
