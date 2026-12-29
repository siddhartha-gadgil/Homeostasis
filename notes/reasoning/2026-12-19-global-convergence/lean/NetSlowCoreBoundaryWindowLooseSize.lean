import NetSlowCoreBoundaryWindowLooseData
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

theorem Bounds.small (b : Bounds S v w M) (hu : u ∈ S) {i : Fin 6} {t : ℝ} (h : w i ≤ t) :
    |coord (u-v) i| ≤ t*M := (b.limits _ hu i).trans (by
  rw [mul_comm t]
  exact mul_le_mul_of_nonneg_left h b.pos.le)

set_option maxHeartbeats 1200000 in
theorem removal (d : Data k m E R q S v) (bnd : Bounds S v w M)
    (hu : u ∈ S) : |u 7-v 7| ≤ 7*M := by
  have c := d.core
  have r := d.ref
  have hm := d.hm
  have mn := bnd.pos.le
  obtain ⟨z,hz,eq,bd⟩ := at_extreme c hu (F := fun x => x 7)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 7) v
  apply bd.trans
  have x := bnd.small hz bnd.fifth
  have y : |z 6-v 6| ≤ 129*M := by
    rw [output r.tv (c.totals z hz)]
    apply (abs_sub _ _).trans
    linarith only [bnd.small hz bnd.second,bnd.small hz bnd.fourth.le]
  have hp := r.hp.2 7
  simp [velocity,envz_field] at eq hp
  have a : (k 9+k 10+m+k 8*v 6)*(z 7-v 7) =
      k 8*v 6*coord (z-v) 4+k 8*z 0*(z 6-v 6) := by
    simp [coord]
    linarith only [eq,hp]
  have hk := d.hk
  have nn := c.nonneg z hz
  have tot : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (c.totals _ hz) 0
  have g := mul_nonneg (hk 8).le (nn 0)
  have l : k 8*z 0 ≤ q := (mul_le_mul_of_nonneg_left
    (by linarith only [tot,nn 1,nn 2,nn 3,nn 5,nn 7] : z 0 ≤ E) (hk 8).le).trans d.weak
  have f := d.out
  have b := mul_pos (hk 8) (r.hp.1 6)
  have p := add_pos (add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm) b
  have j := abs_add_le (k 8*v 6*coord (z-v) 4) (k 8*z 0*(z 6-v 6))
  rw [← a,abs_mul,abs_of_pos p,abs_mul,abs_of_pos b,abs_mul,abs_of_nonneg g] at j
  apply le_of_mul_le_mul_left _ p
  linarith only [j,mul_le_mul_of_nonneg_left x b.le,mul_le_mul_of_nonneg_left y g,
    mul_le_mul_of_nonneg_right f mn,mul_le_mul_of_nonneg_right l mn,
    mul_le_mul_of_nonneg_right d.kin.choose_spec.hydro mn,
    mul_nonneg (hk 9).le mn,mul_nonneg hm mn,mul_nonneg b.le mn,mul_nonneg d.pq.le mn]


end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.removal
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
