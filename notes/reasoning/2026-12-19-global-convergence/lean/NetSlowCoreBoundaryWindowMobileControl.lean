import NetSlowCoreBoundaryWindowMobileApply
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q e M : ℝ} {w : Six}

set_option maxHeartbeats 1500000 in
theorem signed_control (d : Data k m E R q S v) (box : Bounds S v w M)
    (low : m ≤ q/5) (hu : u ∈ S) {σ : ℝ} (hs : |σ| = 1) :
    σ*coord (u-v) 2 ≤ 107*M ∧ σ*coord (u-v) 3 ≤ 107*M := by
  have bal : Balance k m E R S v := by
    rcases d.hm.eq_or_lt with e|e
    · subst m
      exact closed d.kin.choose_spec d.he d.core (d.stock rfl) d.ref
    exact growing d.kin.choose_spec e d.core d.ref
  obtain ⟨δ,a,b,g,n,pd,pa,pb,pg,pn,dd,ba,dr⟩ := bal
  obtain ⟨l,hl,z,hz,eq,best⟩ := select d.core hu v a b g n δ M σ
    (by intro e; simp [e] at hs)
  obtain ⟨A,B,ha,_,hp,rfl,sm,h⟩ := dr z hz
  have f := apply_frame d box low hz hs pd.1 dd ha hp sm
  have peak := active f hl (envelope hz best) (stationary d hz h eq)
  have dist (j : ℝ) (x) (hx : x ∈ S) :=
    distance_to_tilt box hx d.ref.tv (d.core.totals x hx) j pa pb pg pn ba
  have limit : score v a b g n δ M σ l z ≤ 73*M := by
    have o := oriented (show |-σ| = 1 by rwa [abs_neg]) (dist l z hz)
    unfold score
    linarith only [peak,o,mul_nonneg (abs_nonneg (l-δ)) box.pos.le]
  have edge (j : ℝ) (hj : j ∈ ({0,δ,57/50} : Finset ℝ)) (lim : |j-δ| ≤ 57/50) :
      σ*coord (u-v) 2+j*(σ*(u 7-v 7)) ≤ 107*M := by
    have t := (best j hj u hu).trans limit
    unfold score at t
    linarith only [t,oriented hs (dist j u hu),mul_le_mul_of_nonneg_right lim box.pos.le,box.pos]
  have bot := edge 0 (by simp) (by rw [abs_le]; constructor <;> linarith [pd.1])
  have up := edge (57/50) (by simp) (by rw [abs_le]; constructor <;> linarith [pd.1])
  have e : coord (u-v) 3 = coord (u-v) 2+(u 7-v 7) := by simp [coord]
  rw [e]
  constructor <;> linarith only [bot,up]

theorem controlled (d : Data k m E R q S v) (box : Bounds S v w M)
    (low : m ≤ q/5) (hu : u ∈ S) :
    |coord (u-v) 2| ≤ 107*M ∧ |coord (u-v) 3| ≤ 107*M := by
  have a := signed_control d box low hu (σ := 1) (by norm_num)
  have b := signed_control d box low hu (σ := -1) (by norm_num)
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [a,b]
end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.controlled
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
