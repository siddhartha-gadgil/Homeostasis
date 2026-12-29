import NetSlowCoreBoundaryWindowLowInputRare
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

variable {σ : ℝ}

theorem rare_rigid (h : Assumptions k m E R (η/2) S v) (r : Rare k E R η σ δ)
    (hu : u ∈ S) : u = v := by
  have ep : 0 < η := by linarith [h.ep]
  have d := enlarge h (show η/2 ≤ η by linarith) (show η ≤ 1/100 by linarith [r.tiny,r.small])
  by_contra ne
  obtain ⟨x,hx,mx⟩ := d.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => ‖z-v‖) by fun_prop).continuousOn
  let M := ‖x-v‖
  have pos : 0 < M := (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le (mx hu)
  have all (z) (hz : z ∈ S) (i) : |z i-v i| ≤ M := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z-v) i).trans (mx hz)
  have e := rare_dual h r pos all
  have z := enlarge d d.small le_rfl
  have basic : Basic σ M (η*M) S v :=
    ⟨pos,(mul_pos ep pos).le,all,e.h,fun _ hz => dual_donor d e r.sep hz,
      fun _ hz => (e.c _ hz).trans (mul_le_mul_of_nonneg_right (by linarith [r.tiny]) pos.le)⟩
  have cap : η*M ≤ 1/100*M/20 := by
    linarith only [pos,mul_le_mul_of_nonneg_right r.tiny pos.le,mul_le_mul_of_nonneg_right r.small pos.le]
  have s (y) (hy : y ∈ S) := sensor d basic cap r.exchange
    (show σ ≤ 1/100/100 by linarith [r.small]) (by norm_num) hy
  have q : Bounds k (1/100) M (η*M) S v := by
    refine ⟨⟨pos,basic.hp,all,e.h,?_,?_⟩,?_⟩
    · exact fun y hy => (basic.p y hy).trans (mul_le_mul_of_nonneg_right (by linarith [r.small]) pos.le)
    · exact fun y hy => (e.c y hy).trans (mul_le_mul_of_nonneg_right d.small pos.le)
    intro y hy
    linarith only [(s y hy).2,pos,mul_nonneg (Critical.coeff d.hk).2.1.le (abs_nonneg (y 2-v 2))]
  have ft (y) (hy : y ∈ S) : k 4*|y 2-v 2| ≤ 1/100*k 10*M := by
    linarith only [input_bound d.hk (atp d all hy),mul_le_mul_of_nonneg_right z.exit pos.le]
  have f := free z q ft hx
  obtain ⟨a,t⟩ := s x hx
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

theorem rare_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (ep : 0 < η)
    (r : Rare k E R η σ δ) (exit : input k ≤ η/2*k 10) :
    Cut.ClassGlobal k m E R := by
  have hy : Growth.Y k < R := by
    by_contra! bad
    linarith only [r.reserve,he,mul_le_mul_of_nonneg_left bad ep.le,mul_pos ep he]
  have pr := (Growth.Y_pos hk).trans hy
  obtain ⟨v,hp,tv⟩ := steady hk hm he pr (fun _ => hy)
  apply Cut.class_global hk he pr hm (fun _ => hy)
  intro S c st x hx u hu
  have l : ratio k ≤ η/2 := by
    apply le_of_mul_le_mul_right _ (hk 1)
    have eq : ratio k*k 1 = input k := by
      have a := hk 1
      have b := hk 3
      have f := hk 4
      unfold ratio input
      field_simp
    linarith only [eq,r.ff,mul_pos ep (hk 1)]
  have d : Assumptions k m E R (η/2) S v :=
    ⟨hk,hm,he,half_pos ep,by linarith [r.tiny,r.small],l,exit,c,st,⟨hp,tv⟩⟩
  exact (rare_rigid d r hx).trans (rare_rigid d r hu).symm

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rare_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
