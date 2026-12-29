import NetSlowCoreBoundaryWindowExcessGrowing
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

set_option maxHeartbeats 900000 in
theorem recover (h : Hyp k E R q) (hm : 0 ≤ m) (c : Core k m E R S)
    (st : m = 0 → ∀ w ∈ S, 0 < Critical.W k w)
    (r : Ref k m E R v) (slow : k 8*E ≤ q) (box : Box S v M)
    (mn : 0 ≤ M) (hu : u ∈ S) : |coord (u-v) 2| ≤ 90*M := by
  have bal : Balance k m E R S v := by
    rcases hm.eq_or_lt with e|e
    · subst m
      exact closed h.kinetic.choose_spec.common h.sensor c (st rfl) r
    exact growing h.kinetic.choose_spec.common e c r
  obtain ⟨δ,a,b,g,n,pd,pa,pb,pg,pn,_,_,dr⟩ := bal
  obtain ⟨z,hz,eq,peak⟩ := form_peak c hu v δ a b g n
  obtain ⟨A,B,ha,hb,hp,_,_,d⟩ := dr z hz
  rw [eq] at d
  have hold' := hold h hm c r slow box mn hz
  have stat : |coord (z-v) 2| ≤ 12*M := by
    have e : (A+B+m)*coord (z-v) 2 = A*coord (z-v) 0+B*(coord (z-v) 1-(z 7-v 7)) := by
      rw [output r.tv (c.totals z hz)] at d
      simp [coord] at d ⊢
      linarith only [d]
    have lim := (abs_sub _ _).trans (add_le_add (box z hz 1) hold')
    have f := box z hz 0
    simp [weights] at f lim
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left f ha,mul_le_mul_of_nonneg_left lim hb,
      mul_nonneg ha mn,mul_nonneg hm mn]
  have j := abs_le.mp (discrepancy box hu r.tv (c.totals u hu)
    (hold h hm c r slow box mn hu) pd pa pb pg pn)
  have l := abs_le.mp (discrepancy box hz r.tv (c.totals z hz) hold' pd pa pb pg pn)
  have f : |form δ a b g n z-form δ a b g n v| ≤ 51*M := by
    rw [abs_le]
    constructor <;> linarith only [l,abs_le.mp stat]
  rw [abs_le]
  constructor <;> linarith only [j,abs_le.mp (peak.trans f)]

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.recover
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
