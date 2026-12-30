import NetSlowCoreBoundaryWindowLowInputRow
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

def mean (m E : ℝ) (v : Species) := m*(v 3+v 5+v 6+v 7)/E

structure Five (k : Nine.Rates) (m E : ℝ) (v : Species) (a b g n d : ℝ) : Prop where
  donor : a*m+b*k 5*v 4 = mean m E v
  bound : a*(k 7+m)-b*(k 6+k 7+m) = mean m E v
  atp : (1-a)*k 4-g*(k 3+k 4+m) = mean m E v
  free : g*k 2-n*k 1 = mean m E v
  removal : d*(k 9+k 10+m)+n*m-k 10 = mean m E v

theorem Five.unique (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (p : 0 < v 4)
    {a' b' g' n' d' : ℝ} (x : Five k m E v a b g n d) (y : Five k m E v a' b' g' n' d') :
    a = a' ∧ b = b' ∧ g = g' ∧ n = n' ∧ d = d' := by
  have c := add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm
  have h : a = a' := by
    apply mul_right_cancel₀ (add_pos_of_nonneg_of_pos (mul_nonneg hm c.le)
      (mul_pos (mul_pos (hk 5) p) (add_pos_of_pos_of_nonneg (hk 7) hm))).ne'
    linear_combination (k 6+k 7+m)*(x.donor-y.donor) + k 5*v 4*(x.bound-y.bound)
  subst a'
  have j : b = b' := by
    apply mul_right_cancel₀ c.ne'
    linear_combination y.bound-x.bound
  have l : g = g' := by
    apply mul_right_cancel₀ (add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm).ne'
    linear_combination y.atp-x.atp
  subst g'
  have z : n = n' := by
    apply mul_right_cancel₀ (hk 1).ne'
    linear_combination y.free-x.free
  subst n'
  refine ⟨rfl,j,rfl,rfl,?_⟩
  apply mul_right_cancel₀ (add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm).ne'
  linear_combination x.removal-y.removal

theorem five_of_balanced (he : 0 < E) {γ t j l w B s : ℝ}
    (z : BalanceRow k m E v n γ t j l w B s d) :
    Five k m E v (s*t) (s*t*j) (l+(1-s)*(γ-l)) ((1-s)*n) d := by
  have mu : mean m E v = s*w := (div_eq_iff he.ne').mpr z.total.symm
  constructor
  · linear_combination s*z.wu - mu
  · linear_combination s*z.wu - s*t*z.je - mu
  · linear_combination s*z.wt - (1-s)*z.hg - mu
  · linear_combination s*z.wc - (1-s)*z.hn - mu
  have de := z.drift 0 ![0,0,0,0,0,0,0,E] (by simp)
  norm_num [balancedRow,Driven.mixed,Driven.residual,velocity,envz_field] at de
  apply mul_right_cancel₀ he.ne'
  linarith only [de,z.total,congrArg (fun x => x*E) mu]

theorem five_exists (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (r : Ref k m E R v) :
    ∃ a b g n d, Five k m E v a b g n d := by
  rcases hm.eq_or_lt with e|p
  · subst m
    refine ⟨0,0,1-τ k,ratio k,β k,?_⟩
    have h1 := hk 1
    have h3 := add_pos (hk 3) (hk 4)
    have h9 := add_pos (hk 9) (hk 10)
    constructor <;> simp [mean,τ,ratio,β] <;> field_simp <;> ring
  obtain ⟨_,_,_,_,_,_,_,_,z⟩ := balanced_exists hk p r.hp
  exact ⟨_,_,_,_,_,five_of_balanced he z⟩

set_option maxHeartbeats 1700000 in
theorem five_identity (he : 0 < E) (r : Ref k m E R v) (q : Five k m E v a b g n d)
    (tx : envzCons x = ![E,R]) :
    form d a b g n (velocity k m E R x) =
      b*k 5*x 3*(x 4-v 4)-d*k 8*x 0*(x 6-v 6)+m*((x 4-x 3)-(v 4-v 3)) := by
  let F (y : Species) := b*k 5*y 3*(y 4-v 4)-d*k 8*y 0*(y 6-v 6)+m*((y 4-y 3)-(v 4-v 3))
  let A := n*(k 0+m)-d*k 8*v 6-mean m E v
  have coeff (y : Species) (ty : envzCons y = ![E,R]) :
      form d a b g n (velocity k m E R y) - F y = A*y 0 := by
    have e : y 0+y 1+y 2+y 3+y 5+y 7 = E := congrFun ty 0
    have i : y 4+y 5+y 6+y 7 = R := congrFun ty 1
    have j : v 4+v 5+v 6+v 7 = R := congrFun r.tv 1
    have u : mean m E v * E = m*(v 3+v 5+v 6+v 7) := div_mul_cancel₀ _ he.ne'
    simp [form,velocity,envz_field,F,A]
    linear_combination y 3*q.donor + y 5*q.bound + y 2*q.atp + y 1*q.free +
      y 7*q.removal + mean m E v*e + u - m*i + m*j
  have av := coeff v r.tv
  rw [show velocity k m E R v = 0 from funext r.hp.2] at av
  have az : A = 0 := by
    apply mul_right_cancel₀ (r.hp.1 0).ne'
    simpa [F,form] using av.symm
  have eq := coeff x tx
  rw [az,zero_mul] at eq
  exact sub_eq_zero.mp eq

set_option maxHeartbeats 1900000 in
theorem five_bounds (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (r : Ref k m E R v) (q : Five k m E v a b g n d) :
    0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ g ∈ Icc (0:ℝ) (1-τ k) ∧ n ∈ Icc (0:ℝ) (ratio k) ∧
    0 ≤ d ∧ k 10-ratio k*m ≤ d*(k 9+k 10+m) ∧ d*(k 9+k 10+m) ≤ k 10+input k ∧
    (1/2 < a → 0 < m ∧ k 7*k 5*v 4*E ≤ 2*m*(E+R)*(k 5*v 4+k 6+k 7+m)) := by
  obtain ⟨pa,pt,pb,_⟩ := Critical.coeff hk
  have n0 := r.hp.1
  have bounds : 0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ g ∈ Icc (0:ℝ) (1-τ k) ∧
      n ∈ Icc (0:ℝ) (ratio k) ∧ 0 ≤ d := by
    rcases hm.eq_or_lt with e|p
    · subst m
      have z : Five k 0 E v 0 0 (1-τ k) (ratio k) (β k) := by
        have h1 := hk 1
        have h3 := add_pos (hk 3) (hk 4)
        have h9 := add_pos (hk 9) (hk 10)
        constructor <;> simp [mean,τ,ratio,β] <;> field_simp <;> ring
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := q.unique hk le_rfl (n0 4) z
      have h : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
      exact ⟨le_rfl,le_rfl,zero_le_one,⟨sub_nonneg.mpr h,le_rfl⟩,⟨pa.le,le_rfl⟩,pb.le⟩
    obtain ⟨γ,t,j,l,w,B,s,D,z⟩ := balanced_exists hk p r.hp
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := q.unique hk p.le (n0 4) (five_of_balanced he z)
    have low : loadRatio k m ≤ ratio k := by
      unfold loadRatio ratio
      exact div_le_div_of_nonneg_left (mul_pos (hk 2) (hk 4)).le
        (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p.le) (hk 1).le)
    have a0 := mul_nonneg z.hs z.ht
    have h : γ ≤ 1-τ k := by
      rw [τ,le_sub_comm,div_le_iff₀ (add_pos (hk 3) (hk 4))]
      linarith only [z.hg,mul_nonneg (z.hl.trans z.lg) p.le]
    exact ⟨mul_nonneg a0 z.hj,mul_le_of_le_one_right a0 z.j1,
      (mul_le_of_le_one_right z.hs z.t1).trans z.s1,
      ⟨add_nonneg z.hl (mul_nonneg (sub_nonneg.mpr z.s1) (sub_nonneg.mpr z.lg)),
        by linarith only [h,mul_nonneg z.hs (sub_nonneg.mpr z.lg)]⟩,
      ⟨mul_nonneg (sub_nonneg.mpr z.s1) z.hn₀.le,
        (mul_le_of_le_one_left z.hn₀.le (sub_le_self _ z.hs)).trans low⟩,z.hd⟩
  obtain ⟨b0,ba,a1,gg,nn,dd⟩ := bounds
  have pos : 0 ≤ mean m E v := div_nonneg
    (mul_nonneg hm (add_pos (add_pos (add_pos (n0 3) (n0 5)) (n0 6)) (n0 7)).le) he.le
  have cap : g*k 2 ≤ input k := by
    unfold input
    rw [le_div_iff₀ (add_pos (hk 3) (hk 4))]
    have h := (le_sub_comm.mp gg.2)
    rw [τ,div_le_iff₀ (add_pos (hk 3) (hk 4))] at h
    linarith only [mul_le_mul_of_nonneg_left h (hk 2).le]
  refine ⟨b0,ba,a1,gg,nn,dd,?_,?_,?_⟩
  · linarith only [q.removal,pos,mul_le_mul_of_nonneg_right nn.2 hm]
  · linarith only [q.removal,q.free,cap,mul_nonneg nn.1 hm,mul_nonneg nn.1 (hk 1).le]
  intro large
  have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun r.tv 0
  have tr : v 4+v 5+v 6+v 7 = R := congrFun r.tv 1
  have mu : mean m E v * E ≤ m*(E+R) := by
    unfold mean
    rw [div_mul_cancel₀ _ he.ne']
    exact mul_le_mul_of_nonneg_left (by linarith only [te,tr,n0 0,n0 1,n0 2,n0 4,n0 5,n0 7]) hm
  have c := add_pos_of_pos_of_nonneg (add_pos (add_pos (mul_pos (hk 5) (n0 4)) (hk 6)) (hk 7)) hm
  have h : a*(k 7*k 5*v 4) ≤ mean m E v*(k 5*v 4+k 6+k 7+m) := by
    linarith only [congrArg (fun x => x*(k 5*v 4)) q.bound,
      congrArg (fun x => x*(k 6+k 7+m)) q.donor,
      mul_nonneg (mul_nonneg (b0.trans ba) hm) c.le]
  have r0 := mul_pos (mul_pos (mul_pos (hk 7) (hk 5)) (n0 4)) he
  have strong : k 7*k 5*v 4*E < 2*m*(E+R)*(k 5*v 4+k 6+k 7+m) := by
    linarith only [mul_lt_mul_of_pos_right large r0,mul_le_mul_of_nonneg_right
      h he.le,mul_le_mul_of_nonneg_right mu c.le]
  refine ⟨hm.lt_of_ne ?_,strong.le⟩
  rintro rfl
  linarith only [strong,r0]

#print axioms five_of_balanced
#print axioms five_identity
#print axioms five_bounds
end LowInput
end Window
end Rim
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
