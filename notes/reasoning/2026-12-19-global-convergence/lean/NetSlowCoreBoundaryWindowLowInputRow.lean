import NetSlowCoreBoundaryWindowMobileFamily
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

def input (k : Nine.Rates) := k 2*k 4/(k 3+k 4)

theorem input_bound (hk : ∀ i, 0 < k i) {T Z : ℝ}
    (h : (k 3+k 4)*T ≤ k 2*Z) : k 4*T ≤ input k*Z := by
  unfold input
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos (hk 3) (hk 4))]
  linarith only [mul_le_mul_of_nonneg_left h (hk 4).le]

structure Assumptions (k : Nine.Rates) (m E R η : ℝ) (S : Set Species) (v : Species) : Prop where
  hk : ∀ i, 0 < k i
  hm : 0 ≤ m
  he : 0 < E
  ep : 0 < η
  small : η ≤ 1/100
  load : ratio k ≤ η
  exit : input k ≤ η*k 10
  core : Core k m E R S
  stock : m = 0 → ∀ z ∈ S, 0 < Critical.W k z
  ref : Ref k m E R v

def Margin (k : Nine.Rates) (η : ℝ) : Prop :=
  4000*η*(k 9+3*k 10) ≤ min (k 9) (k 10)

def Row (k : Nine.Rates) (m E R η : ℝ) (S : Set Species) (v : Species) :=
  ∃ δ a b g n : ℝ, δ ∈ Icc 0 (1+η) ∧ a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ g ∈ Icc 0 (1-τ k) ∧
    n ∈ Icc 0 η ∧
    (a ≤ 1/2 ∨ (0 < m ∧ k 7*k 5*v 4*E ≤ 2*m*(E+R)*(k 5*v 4+k 6+k 7+m))) ∧
    (Margin k η → m ≤ 2*k 10 → δ ∈ Icc (1000*η) (1-1000*η)) ∧ ∀ z ∈ S, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < A+B+m ∧
      A*(z 4-v 4)-B*(z 6-v 6)+m*coord (z-v) 2 = form δ a b g n (velocity k m E R z)

theorem static_row (hk : ∀ i, 0 < k i) (f : ratio k ≤ η) (ep : 0 < η) (he : 0 < E) (c : Core k 0 E R S)
    (st : ∀ z ∈ S, 0 < Critical.W k z) (r : Ref k 0 E R v) :
    Row k 0 E R η S v := by
  obtain ⟨a,t,b,l⟩ := Critical.coeff hk
  have b1 : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  have t1 : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  refine ⟨β k,0,0,1-τ k,ratio k,⟨b.le,by linarith⟩,by norm_num,by norm_num,
    ⟨by linarith,by linarith⟩,⟨a.le,by linarith [f]⟩,Or.inl (by norm_num),?_,?_⟩
  · intro h _
    obtain ⟨a,b⟩ := le_min_iff.mp h
    have t : β k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
    constructor <;> apply le_of_mul_le_mul_right _ (add_pos (hk 9) (hk 10)) <;>
      linarith only [a,b,t,mul_pos ep (hk 10),hk 9,hk 10]
  intro z hz
  have drift (x : Species) :
      form (β k) 0 0 (1-τ k) (ratio k) (velocity k 0 E R x) =
      -(k 8*β k*x 0*(x 6-Growth.Y k)) := by
    have w := Critical.drift (m := 0) (E := E) (R := R) hk x
    simp [form,Critical.W,velocity,envz_field] at w ⊢
    linarith only [w]
  have av := drift v
  rw [show velocity k 0 E R v = 0 from funext r.hp.2] at av
  have out : v 6 = Growth.Y k := by
    have ne := (mul_pos l (r.hp.1 0)).ne'
    simpa [form,ne,(hk 8).ne',b.ne',(r.hp.1 0).ne',sub_eq_zero] using av
  have pos := mul_pos l (Core.adp hk he c z hz (st z hz))
  refine ⟨0,k 8*β k*z 0,le_rfl,pos.le,by simpa using pos,?_⟩
  rw [drift,out]
  ring

set_option maxHeartbeats 3000000 in
theorem balance (h : Assumptions k m E R η S v) : Row k m E R η S v := by
  have c := h.core
  have r := h.ref
  have hk := h.hk
  have f := h.load
  rcases h.hm.eq_or_lt with q|hm
  · subst m
    exact static_row hk f h.ep h.he c (h.stock rfl) r
  obtain ⟨γ,t,j,l,w,b,s,d,z⟩ := balanced_exists hk hm r.hp
  let n := loadRatio k m
  have pn : 0 < n := z.hn₀
  have low : n ≤ η := by
    unfold n loadRatio
    rw [div_le_iff₀ (mul_pos (hk 1) (add_pos (add_pos (hk 3) (hk 4)) hm))]
    rw [ratio,div_le_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))] at f
    linarith only [f,mul_pos h.ep (mul_pos (hk 1) hm)]
  have cap : γ*k 2 ≤ input k := by
    unfold input
    rw [le_div_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [congrArg (fun r => k 2*r) z.hg,
      mul_nonneg (mul_nonneg (hk 2).le (z.hl.trans z.lg)) hm.le]
  have d2 : d ≤ 1+η := by
    apply le_of_mul_le_mul_right _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    linarith only [z.cost,mul_le_mul_of_nonneg_right z.s1 z.hw.le,z.wc,
      mul_le_mul_of_nonneg_right z.lg (hk 2).le,cap,
      h.exit,hk 9,hm,mul_pos h.ep (hk 9),mul_pos h.ep hm]
  have a := mul_nonneg z.hs z.ht
  have a1 : s*t ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left z.t1 z.hs,z.s1]
  have b1 : s*t*j ≤ 1 := by linarith only [a1,mul_le_mul_of_nonneg_left z.j1 a]
  have g : l+(1-s)*(γ-l) ∈ Icc (0:ℝ) (1-τ k) := by
    constructor
    · exact add_nonneg z.hl (mul_nonneg (sub_nonneg.mpr z.s1) (sub_nonneg.mpr z.lg))
    have bound : γ ≤ 1-τ k := by
      rw [τ,le_sub_comm,div_le_iff₀ (add_pos (hk 3) (hk 4))]
      linarith only [z.hg,mul_nonneg (z.hl.trans z.lg) hm.le]
    linarith only [bound,mul_nonneg z.hs (sub_nonneg.mpr z.lg)]
  refine ⟨d,s*t,s*t*j,l+(1-s)*(γ-l),(1-s)*n,⟨z.hd,d2⟩,⟨a,a1⟩,
    ⟨mul_nonneg a z.hj,b1⟩,g,⟨mul_nonneg (sub_nonneg.mpr z.s1) pn.le,
      by linarith only [low,mul_nonneg z.hs pn.le]⟩,?_,?_,?_⟩
  · rcases le_or_gt (s*t) (1/2) with small|large
    · exact Or.inl small
    right
    refine ⟨hm,?_⟩
    have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun r.tv 0
    have tr : v 4+v 5+v 6+v 7 = R := congrFun r.tv 1
    have pp := mul_pos (hk 5) (r.hp.1 4)
    have u := r.hp.1
    have cost : j*(k 5*v 4)*E ≤ 2*m*(E+R) := by
      linarith only [z.total,congrArg (fun x => s*x*E) z.wu,
        mul_le_mul_of_nonneg_right large.le (mul_nonneg (mul_nonneg z.hj pp.le) h.he.le),
        mul_nonneg (mul_nonneg a hm.le) h.he.le,
        mul_le_mul_of_nonneg_left (show v 3+v 5+v 6+v 7 ≤ E+R by
          linarith only [te,tr,u 0,u 1,u 2,u 4,u 5,u 7]) hm.le]
    linarith only [mul_le_mul_of_nonneg_right cost
      (add_pos (add_pos (add_pos pp (hk 6)) (hk 7)) hm).le,
      congrArg (fun x => x*k 5*v 4*E) z.je]
  · intro marg small
    obtain ⟨u,vv⟩ := le_min_iff.mp marg
    have de := z.drift R ![0,0,0,0,0,0,0,E] (by simp)
    norm_num [balancedRow,Driven.mixed,Driven.residual,velocity,envz_field] at de
    have lower : k 10-η*m ≤ d*(k 9+k 10+m) := by
      apply le_of_mul_le_mul_right _ h.he
      change loadRatio k m ≤ η at low
      linarith only [de,mul_le_mul_of_nonneg_right low (mul_pos hm h.he).le,
        mul_nonneg (mul_nonneg z.hs z.hn₀.le) (mul_pos hm h.he).le,
        mul_pos hm (r.hp.1 3),mul_pos hm (r.hp.1 5),mul_pos hm (r.hp.1 6),mul_pos hm (r.hp.1 7)]
    constructor
    · apply le_of_mul_le_mul_right _ (add_pos (add_pos (hk 9) (hk 10)) hm)
      linarith only [vv,lower,mul_le_mul_of_nonneg_left small h.ep.le,mul_pos h.ep (hk 9),mul_pos h.ep (hk 10),hk 10]
    apply le_of_mul_le_mul_right _ (add_pos (add_pos (hk 9) (hk 10)) hm)
    linarith only [u,z.cost,mul_le_mul_of_nonneg_right z.s1 z.hw.le,z.wc,
      mul_le_mul_of_nonneg_right z.lg (hk 2).le,cap,h.exit,hm,
      mul_le_mul_of_nonneg_left small h.ep.le,mul_pos h.ep (hk 9),mul_pos h.ep (hk 10),hk 9]
  intro x hx
  have non := c.nonneg _ hx
  have ap := mul_nonneg (mul_nonneg (mul_nonneg a z.hj) (hk 5).le) (non 3)
  have bp := mul_nonneg (mul_nonneg z.hd (hk 8).le) (non 0)
  refine ⟨_,_,ap,bp,add_pos_of_nonneg_of_pos (add_nonneg ap bp) hm,?_⟩
  have dr := z.drift R x (congrFun (c.totals x hx) 0)
  unfold balancedRow Driven.mixed Driven.residual at dr
  unfold form
  have a' := congrFun (c.totals x hx) 1
  have b' := congrFun r.tv 1
  simp [envzCons,coord] at a' b' ⊢
  linarith only [dr,congrArg (fun t => m*t) a',congrArg (fun t => m*t) b']

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.balance
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
