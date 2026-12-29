import NetSlowCoreBoundaryWindowFastRows
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Fast
variable {q : ℝ}

theorem fast_global (h : Regime k E R q) (hm : 0 ≤ m) :
    Cut.ClassGlobal k m E R := by
  have he := h.sensor
  have hr := he.trans_le h.reserve
  have hk := h.pos
  have hy : m = 0 → Growth.Y k < R := fun _ => (level h).2
  obtain ⟨v,hp,tv⟩ := steady hk hm he hr hy
  obtain ⟨sr,sa⟩ := supply h hm hp tv
  apply Window.global hk he hr hm hy tv (funext hp.2) (feasible h hm)
  intro S c st u hu i
  have n := c.nonneg u hu
  have pd : (0:ℝ) < 1/40 := by norm_num
  have bd : 1/40 ≤ β k := by linarith only [(branch h).2]
  have pl : 0 ≤ E/20 := by positivity
  have pp : 0 < 3*E/20 := by positivity
  have p := donor_bound hk he hm c st pd bd pl (level h).1 pp (feed h) (space h) hu
  have r := Window.reserve hk he hm c st pd bd pl (level h).1 hu
  have tau : 0 ≤ 1-τ k := by
    rw [sub_nonneg,τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  have tr : u 4+u 5+u 6+u 7 = R := congrFun (c.totals u hu) 1
  have y : u 6 ≤ 11*E/10 := by
    linarith only [tr,r,n 5,n 7,n 3,mul_nonneg tau (n 2),
      mul_le_mul_of_nonneg_right (branch h).1 he.le]
  exact ⟨k 5*v 4,k 5*u 3,k 8*v 0,k 8*u 6,mul_nonneg (hk 5).le (n 3),
    (mul_pos (hk 8) (hp.1 0)).le,mul_nonneg (hk 8).le (n 6),
    by constructor <;> ring,costs h hm sr sa _ _ p y i⟩

theorem expanding_family (hm : 0 ≤ m) (he : 20 ≤ E) (hr : E ≤ R) :
    Cut.ClassGlobal Expansion.rates m E R := by
  apply fast_global (q := 1) _ hm
  constructor
  · exact Expansion.positive.1
  · linarith
  · exact hr
  all_goals norm_num [Expansion.rates]
  all_goals linarith


end Fast

end Window
end Rim
#print axioms Rim.Window.Fast.expanding_family
#print axioms Rim.Window.Fast.fast_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
