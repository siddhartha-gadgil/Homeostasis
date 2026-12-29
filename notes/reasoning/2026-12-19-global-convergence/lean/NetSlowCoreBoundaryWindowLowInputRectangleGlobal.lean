import NetSlowCoreBoundaryWindowLowInputRectangle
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

variable {ε U : ℝ}

variable {σ r : ℝ}

theorem rectangle_rigid (d : Assumptions k m E R η S v) (g : Rectangle k E R r η σ)
    (hu : u ∈ S) : u = v := by
  by_contra ne
  obtain ⟨x,hx,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => ‖z-v‖) by fun_prop).continuousOn
  let M := ‖x-v‖
  have pos : 0 < M := (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le (mx hu)
  have all (z) (hz : z ∈ S) (i) : |z i-v i| ≤ M := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z-v) i).trans (mx hz)
  have e := pair_bounds d pos all g.bind g.clear g.sel g.drive_small
  have z := enlarge d d.small le_rfl
  have basic : Basic (2*σ) M (η*M) S v :=
    ⟨pos,(mul_pos d.ep pos).le,all,e.h,fun _ hz => rectangle_donor d e g hz,
      fun _ hz => (e.c _ hz).trans (mul_le_mul_of_nonneg_right (by linarith [g.gap,d.ep]) pos.le)⟩
  have q : Bounds k (1/100) M (η*M) S v := by
    have l := mul_le_mul_of_nonneg_right d.small pos.le
    exact ⟨⟨pos,basic.hp,all,e.h,fun y hy => (basic.p y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith [g.small]) pos.le),
      fun y hy => (e.c y hy).trans l⟩,fun y hy => (e.t y hy).trans l⟩
  have ft (y) (hy : y ∈ S) : k 4*|y 2-v 2| ≤ 1/100*k 10*M := by
    linarith only [input_bound d.hk (atp d all hy),mul_le_mul_of_nonneg_right z.exit pos.le]
  have cap : η*M ≤ 1*M/20 := by linarith only [mul_le_mul_of_nonneg_right d.small pos.le,pos]
  have f := free z q ft hx
  obtain ⟨a,t⟩ := sensor d basic cap (by linarith only [g.exchange])
    (by linarith only [g.small]) one_pos hx
  have te : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (d.core.totals _ hx) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  have tr : x 4+x 5+x 6+x 7 = R := congrFun (d.core.totals _ hx) 1
  have ts : v 4+v 5+v 6+v 7 = R := congrFun d.ref.tv 1
  have small : ‖x-v‖ ≤ M/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M/2)).mpr
    intro i
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
    fin_cases i <;> norm_num <;> constructor <;>
      linarith only [te,tv,tr,ts,abs_le.mp a,abs_le.mp f,abs_le.mp (q.p x hx),
        abs_le.mp (q.h x hx),abs_le.mp (q.c x hx),abs_le.mp t,cap,pos]
  change M ≤ M/2 at small
  linarith

theorem rectangle_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (ep : 0 < η)
    (g : Rectangle k E R r η σ) : Cut.ClassGlobal k m E R := by
  have hy : Growth.Y k < R := by linarith [g.reserve,g.rp]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have l : ratio k ≤ η := by
    apply le_of_mul_le_mul_right _ (hk 1)
    have eq : ratio k*k 1 = input k := by
      have a := hk 1
      have b := hk 3
      have f := hk 4
      unfold ratio input
      field_simp
    exact eq.le.trans g.load
  have d : Assumptions k m E R η S v :=
    ⟨hk,hm,he,ep,by linarith [g.gap,g.small],l,g.exit,c,st,⟨hp,tv⟩⟩
  exact (rectangle_rigid d g hx).trans (rectangle_rigid d g hu).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rectangle_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
