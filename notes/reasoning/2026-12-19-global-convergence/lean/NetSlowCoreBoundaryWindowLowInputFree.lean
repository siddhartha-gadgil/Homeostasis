import NetSlowCoreBoundaryWindowLowInputWeight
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

theorem free (h : Assumptions k m E R η S v) (q : Bounds k η M H S v)
    (ft : ∀ z ∈ S, k 4*|z 2-v 2| ≤ η*k 10*M) (hu : u ∈ S) :
    |u 4-v 4| ≤ H+18*η*M := by
  obtain ⟨d,hd,low⟩ := weighted h q
  obtain ⟨z,hz,eq,lim⟩ := at_extreme h.core hu (F := fun x => x 4-x 3)
    (by fun_prop) (fun _ _ a => (hasDerivAt_pi.mp a 4).sub (hasDerivAt_pi.mp a 3)) v
  have id : k 10*(z 7-v 7) = k 4*(z 2-v 2)+m*((z 4-z 3)-(v 4-v 3)) := by
    have a := h.ref.hp.2 4
    have b := h.ref.hp.2 3
    simp [velocity,envz_field] at eq a b
    linarith only [eq,a,b]
  have f := ft z hz
  rw [← abs_of_pos (h.hk 4),← abs_mul] at f
  have pm := mul_pos h.ep q.pos
  have dp : d ≤ 2 := by linarith [hd.2,h.small]
  have peak : |(z 4-z 3)-(v 4-v 3)| ≤ H+17*η*M := by
    rcases le_total 0 ((z 4-z 3)-(v 4-v 3)) with s|s
    · have j : -(η*M) ≤ z 7-v 7 := by
        apply le_of_mul_le_mul_left _ (h.hk 10)
        linarith only [id,mul_nonneg h.hm s,abs_le.mp f]
      rw [abs_of_nonneg s]
      linarith only [abs_le.mp (low z hz),abs_le.mp (q.p z hz),
        mul_le_mul_of_nonneg_left j hd.1,mul_le_mul_of_nonneg_right dp pm.le]
    have j : z 7-v 7 ≤ η*M := by
      apply le_of_mul_le_mul_left _ (h.hk 10)
      linarith only [id,mul_nonpos_of_nonneg_of_nonpos h.hm s,abs_le.mp f]
    rw [abs_of_nonpos s]
    linarith only [abs_le.mp (low z hz),abs_le.mp (q.p z hz),
      mul_le_mul_of_nonneg_left j hd.1,mul_le_mul_of_nonneg_right dp pm.le]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (lim.trans peak),abs_le.mp (q.p u hu)]

theorem removal (h : Assumptions k m E R η S v) (q : Bounds k η M H S v)
    (ft : ∀ z ∈ S, k 4*|z 2-v 2| ≤ η*k 10*M)
    (load : k 8*v 6 ≤ η*(k 9+k 10+m)) (gain : 1000*η*k 8*E ≤ k 9+k 10)
    (hu : u ∈ S) (mx : H ≤ |u 7-v 7|) : H ≤ M/20 := by
  obtain ⟨z,hz,eq,lim⟩ := at_extreme h.core hu (F := fun x => x 7)
    (continuous_apply _) (fun _ _ a => hasDerivAt_pi.mp a 7) v
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (h.core.totals _ hz) 1
  have tv : v 4+v 5+v 6+v 7 = R := congrFun h.ref.tv 1
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (h.core.totals _ hz) 0
  have id : (k 9+k 10+m+k 8*z 0)*(z 7-v 7) =
      k 8*v 6*(z 0-v 0)-k 8*z 0*((z 4-v 4)+(z 5-v 5)) := by
    have a := h.ref.hp.2 7
    simp [velocity,envz_field] at eq a
    linarith only [eq,a,congrArg (fun t => k 8*z 0*t) tr,congrArg (fun t => k 8*z 0*t) tv]
  have n := h.core.nonneg _ hz
  have p := add_pos (h.hk 9) (h.hk 10)
  have j := mul_nonneg (h.hk 8).le (n 0)
  have pp := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg p h.hm) j
  have a := (congrArg abs id).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos pp] at a
  have b := tiny_mul (show k 8*v 6 ∈ Icc (0:ℝ) (η*(k 9+k 10+m)) from
    ⟨(mul_pos (h.hk 8) (h.ref.hp.1 6)).le,load⟩) (q.all _ hz 0)
  have g := tiny_mul (show k 8*z 0 ∈ Icc (0:ℝ) (k 8*z 0) from ⟨j,le_rfl⟩)
    ((abs_add_le _ _).trans (add_le_add (free h q ft hz) (q.c z hz)))
  have le : z 0 ≤ E := by linarith only [te,n 1,n 2,n 3,n 5,n 7]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg p h.hm)
  linarith only [a,b,g,mul_le_mul_of_nonneg_left (mx.trans lim) pp.le,
    mul_le_mul_of_nonneg_right h.small (mul_nonneg h.hm q.pos.le),mul_le_mul_of_nonneg_right gain q.pos.le,
    mul_le_mul_of_nonneg_left le (mul_pos (mul_pos h.ep (h.hk 8)) q.pos).le,
    mul_le_mul_of_nonneg_right h.small (mul_pos p q.pos).le,mul_pos p q.pos,mul_nonneg h.hm q.pos.le]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.removal
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
