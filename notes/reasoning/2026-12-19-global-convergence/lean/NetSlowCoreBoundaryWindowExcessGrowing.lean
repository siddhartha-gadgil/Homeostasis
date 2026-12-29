import NetSlowCoreBoundaryWindowExcessClosed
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

open Driven
set_option maxHeartbeats 1200000 in
theorem growing_ratio (hk : ∀ i, 0 < k i) (f : ratio k ≤ 1/40)
    (sel : 2*k 2 ≤ k 3+k 4) (ph : k 4 ≤ q) (oh : 20*q ≤ k 10) (hm : 0 < m) (c : Core k m E R S)
    (r : Ref k m E R v) : Balance k m E R S v := by
  obtain ⟨γ,t,j,l,w,b,s,d,z⟩ := balanced_exists hk hm r.hp
  let n := loadRatio k m
  have pn : 0 < n := z.hn₀
  have cap : γ*k 2 ≤ k 4 := by
    have p := z.hl.trans z.lg
    linarith only [z.hg,mul_le_mul_of_nonneg_left sel p,
      mul_nonneg p hm.le,hk 4]
  have low : n ≤ 1/20 := by
    unfold n loadRatio
    rw [div_le_iff₀ (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) hm))]
    rw [ratio,div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))] at f
    linarith only [f,mul_pos (hk 1) hm,mul_pos (hk 2) (hk 4)]
  have d2 : d ≤ 21/20 := by
    apply le_of_mul_le_mul_right _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    linarith only [z.cost,mul_le_mul_of_nonneg_right z.s1 z.hw.le,z.wc,
      mul_le_mul_of_nonneg_right z.lg (hk 2).le,cap,ph,oh,
      hk 9,hm,(hk 4).trans_le ph]
  have a := mul_nonneg z.hs z.ht
  have a1 : s*t ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left z.t1 z.hs,z.s1]
  have b1 : s*t*j ≤ 1 := by linarith only [a1,mul_le_mul_of_nonneg_left z.j1 a]
  have g : l+(1-s)*(γ-l) ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg z.hl (mul_nonneg (sub_nonneg.mpr z.s1) (sub_nonneg.mpr z.lg))
    linarith only [z.g1,mul_nonneg z.hs (sub_nonneg.mpr z.lg)]
  refine ⟨d,s*t,s*t*j,l+(1-s)*(γ-l),(1-s)*n,⟨z.hd,by linarith⟩,⟨a,a1⟩,
    ⟨mul_nonneg a z.hj,b1⟩,g,⟨mul_nonneg (sub_nonneg.mpr z.s1) pn.le,
      by linarith only [low,mul_nonneg z.hs pn.le]⟩,d2,by linarith only [mul_le_mul_of_nonneg_left z.j1 a],?_⟩
  intro x hx
  have non := c.nonneg _ hx
  have ap := mul_nonneg (mul_nonneg (mul_nonneg a z.hj) (hk 5).le) (non 3)
  have bp := mul_nonneg (mul_nonneg z.hd (hk 8).le) (non 0)
  refine ⟨_,_,ap,bp,add_pos_of_nonneg_of_pos (add_nonneg ap bp) hm,rfl,?_,?_⟩
  · intro le
    have h₁ : t*j*k 5*x 3 ≤ w := by
      linarith only [z.wu,mul_nonneg z.ht hm.le,
        mul_le_mul_of_nonneg_left le (mul_nonneg (mul_nonneg z.ht z.hj) (hk 5).le)]
    linarith only [mul_le_mul_of_nonneg_left h₁ z.hs,mul_le_mul_of_nonneg_right z.s1 z.hw.le,
      z.wc,mul_le_mul_of_nonneg_right z.lg (hk 2).le,cap]
  have dr := z.drift R x (congrFun (c.totals x hx) 0)
  unfold balancedRow Driven.mixed Driven.residual at dr
  unfold form
  have a' := congrFun (c.totals x hx) 1
  have b' := congrFun r.tv 1
  simp [envzCons,coord] at a' b' ⊢
  linarith only [dr,congrArg (fun t => m*t) a',congrArg (fun t => m*t) b']

theorem growing (h : Fast.Comparisons k q) (hm : 0 < m) (c : Core k m E R S)
    (r : Ref k m E R v) : Balance k m E R S v := by
  exact growing_ratio h.pos (Fast.ratio_le h) h.select h.phos h.hydro hm c r

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.growing
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
