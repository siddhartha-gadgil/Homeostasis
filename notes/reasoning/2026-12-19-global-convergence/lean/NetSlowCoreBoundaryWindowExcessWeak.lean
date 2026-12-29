import NetSlowCoreBoundaryWindowExcessRecovery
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

theorem weak_rigid (h : Hyp k E R q) (hm : 0 ≤ m) (c : Core k m E R S)
    (st : m = 0 → ∀ w ∈ S, 0 < Critical.W k w)
    (r : Ref k m E R v) (slow : k 8*E ≤ q) (hx : x ∈ S) : x = v := by
  let w := weights 110
  have pw : ∀ i, 0 < w i := by intro i; fin_cases i <;> norm_num [w,weights]
  have hk := h.hk
  have tv := r.tv
  have ev : velocity k m E R v = 0 := funext r.hp.2
  choose z hz s eq sign mag mx using fun i => peak c hx v i
  let b (i) := |coord (z i-v) i| / w i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have lim (u) (hu : u ∈ S) (j) : |coord (u-v) j| ≤ b i*w j :=
    (mx j _ hu).trans ((div_le_iff₀ (pw j)).mp (hi j (Finset.mem_univ j)))
  have top : s i * coord (z i-v) i = b i*w i := by
    unfold b
    rw [sign,div_mul_cancel₀ _ (pw i).ne']
  by_contra bad
  have pos : 0 < b i := by
    by_contra! n
    exact bad (separates (c.totals _ hx) tv fun j =>
      abs_nonpos_iff.mp ((lim x hx j).trans (mul_nonpos_of_nonpos_of_nonneg n (pw j).le)))
  have le := recover h hm c st r slow (show Box S v (b i) from lim) pos.le (hz i)
  have n2 : i ≠ 2 := by
    intro e
    have p : |coord (z i-v) i| = b i*w i := (sign i).symm.trans top
    rw [e] at p le pos
    norm_num [w,weights] at p
    linarith only [p,le,pos]
  have n3 : i ≠ 3 := by
    intro e
    have a := hold h hm c r slow (show Box S v (b i) from lim) pos.le (hz i)
    have p : |coord (z i-v) i| = b i*w i := (sign i).symm.trans top
    rw [e] at p le pos a
    norm_num [w,weights,coord] at p le
    have l := abs_le.mp le
    have j := abs_le.mp a
    have t := abs_le.mpr (show -(98*b 3) ≤ z 3 4-v 4-(z 3 3-v 3)+(z 3 7-v 7) ∧
        z 3 4-v 4-(z 3 3-v 3)+(z 3 7-v 7) ≤ 98*b 3 by
      constructor <;> linarith only [l,j])
    linarith only [p,t,pos]
  obtain ⟨g,h,a,y,ph,pa,py,sp,neg⟩ := ordinary h hm c st r (hz i) (le_refl 110) i n2 n3
  have t := compare (m := m) (g := g) hk ph pa py i top
    (fun j => (mag i _).le.trans (lim _ (hz i) j))
  rw [← dynamics (c.totals _ (hz i)) tv sp,ev,sub_zero,eq,mul_zero] at t
  exact (mul_neg_of_pos_of_neg pos neg).not_ge t

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.weak_rigid
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
