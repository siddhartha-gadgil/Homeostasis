import NetSlowCoreBoundaryWindowLoosePeak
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

theorem direct (d : Data k m E R q S v) (b : Bounds S v w M) (hu : u ∈ S)
    {i : Fin 6} (top : Top k m E R v u w M i) :
    0 ≤ cost k m (k 5*v 4) (k 5*u 3) (k 8*v 0) (k 8*u 6) w i := by
  let s : ℝ := if 0 ≤ coord (u-v) i then 1 else -1
  have eq : s*coord (u-v) i = M*w i := by
    rw [← top.1]
    unfold s
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  have p (j) : |s*coord (u-v) j| ≤ M*w j := by
    have a : |s*coord (u-v) j| = |coord (u-v) j| := by unfold s; split <;> simp
    exact a.le.trans (b.limits _ hu j)
  have hk := d.hk
  have n := d.core.nonneg _ hu
  have a := compare (m := m) (g := k 5*v 4) hk (mul_nonneg (hk 5).le (n 3))
    (mul_pos (hk 8) (d.ref.hp.1 0)).le (mul_nonneg (hk 8).le (n 6)) i eq p
  have sp : Window.split k u v (k 5*v 4) (k 5*u 3) (k 8*v 0) (k 8*u 6) := by constructor <;> ring
  rw [← dynamics (d.core.totals _ hu) d.ref.tv sp,
    show velocity k m E R v = 0 from funext d.ref.hp.2,sub_zero,top.2,mul_zero] at a
  exact nonneg_of_mul_nonneg_right a b.pos

theorem quick (d : Data k m E R q S v) (hx : x ∈ S) (fast : 3*q ≤ 2*(k 5*v 4)) :
    x = v := by
  by_contra ne
  obtain ⟨M,b,u,hu,i,top⟩ := witness d hx ne (Or.inr (rfl : largeW = largeW))
  obtain ⟨n2,n3,n4⟩ := central d b hu (by norm_num [largeW]) top
  have a := direct d b hu top
  have z := d.kin.choose_spec
  fin_cases i <;> first | contradiction | norm_num [cost,largeW] at a
  · linarith only [a,fast,ratio_bound d hu,d.hm,z.off,z.phos,d.pq]
  · linarith only [a,d.hm,z.transfer,z.phos,d.pq]
  linarith only [a,d.hm,z.select,d.hk 2]

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.quick
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
