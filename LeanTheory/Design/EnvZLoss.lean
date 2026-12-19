/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZInterior

/-! # Competing sources of error near the EnvZ threshold -/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth

/-- All five perturbations are multiplied by a common small parameter. -/
structure Loss where
  growth : ℝ
  decay : ℝ
  rev5 : ℝ
  rev8 : ℝ
  rev11 : ℝ

namespace Loss

variable (l : Loss) (k : Fin 11 → ℝ)

def field (E I m : ℝ) (x : Fin 8 → ℝ) (i : Fin 8) :=
  let d := l.decay*x 6
  let u := l.rev5*x 3
  let v := l.rev8*x 1*x 6
  let w := l.rev11*x 0*x 4
  envzNet.massActionField k x i + m*(l.growth*(![0,E,0,0,I,0,0,0] i - x i)
    + ![-w,-v,u,-u,d-w,v,-d-v,w] i)

def eqm (E I m : ℝ) (x : Fin 8 → ℝ) :=
  (∀ i, 0 < x i) ∧ x 0+x 1+x 2+x 3+x 5+x 7 = E ∧
    x 4+x 5+x 6+x 7 = I ∧ ∀ i, l.field k E I m x i = 0

def frac (k : Fin 11 → ℝ) := k 4/(k 3+k 4)
def share (k : Fin 11 → ℝ) := k 10/(k 9+k 10)

def sensor := l.growth+(1-frac k)*l.rev5
def regulator := l.growth+l.decay
def forcing (E : ℝ) := l.sensor k*E+l.regulator*Y k

def error (a T p c y h r : ℝ) :=
  l.sensor k*p+l.regulator*y+
    l.growth*(c+(1-share k)*h+frac k*T-J k 0*(a+h)) -
    (1-share k)*l.rev11*a*r

variable {k} {a z T p r c y h m E I : ℝ}

/-- The cofactor combination removes the reaction fluxes of the closed system. -/
theorem p_balance (hk : ∀ i, 0 < k i)
    (hz : k 1 * z = (k 0 + m * l.growth) * a + m * l.growth * h)
    (ht : (k 3 + k 4 + m * l.growth) * T = k 2 * z + m * l.rev5 * p)
    (hh : (k 9 + k 10 + m * l.growth) * h = k 8 * a * y + m * l.rev11 * a * r)
    (hc : k 7 * c = (k 10 + m * l.growth) * h + m * l.regulator * y +
      m * l.rev8 * z * y - m * l.rev11 * a * r)
    (he : Q k 0 * a * (Y k - y) = m * l.error k a T p c y h r) :
    k 4*T+m*l.rev8*z*y = (k 7+m*l.growth)*c+m*(l.growth+l.rev5)*p := by
  have := hk 1; have := hk 3; have := hk 4; have := hk 9; have := hk 10
  have fj : frac k*k 2 = J k 0*k 1 := by
    simp only [frac,J,add_zero]
    field_simp
  have ft : frac k*(k 3+k 4) = k 4 := div_mul_cancel₀ _ (by positivity)
  have sh : share k*(k 9+k 10) = k 10 := div_mul_cancel₀ _ (by positivity)
  have sq : share k*k 8 = Q k 0 := by
    simp only [share,Q,H,g,zero_div,add_zero,zero_mul,one_mul,sub_zero]
    field_simp
  have jy := D_exact hk le_rfl 0
  simp only [D,zero_mul,mul_zero,add_zero,sub_zero] at jy
  unfold error sensor at he
  linear_combination (frac k)*ht + (J k 0)*hz - T*ft + z*fj - hc -
    (share k)*hh + h*sh - (a*y)*sq + a*jy + he

theorem assemble (hk : ∀ i, 0 < k i)
    (hz : k 1 * z = (k 0 + m * l.growth) * a + m * l.growth * h)
    (ht : (k 3 + k 4 + m * l.growth) * T = k 2 * z + m * l.rev5 * p)
    (hh : (k 9 + k 10 + m * l.growth) * h = k 8 * a * y + m * l.rev11 * a * r)
    (hc : k 7 * c = (k 10 + m * l.growth) * h + m * l.regulator * y +
      m * l.rev8 * z * y - m * l.rev11 * a * r)
    (hr : k 5 * p * r + m * l.rev8 * z * y = (k 6 + k 7 + m * l.growth) * c)
    (he : Q k 0 * a * (Y k - y) = m * l.error k a T p c y h r)
    (hE : a + z + T + p + c + h = E) (hi : r + c + y + h = I) :
    ∀ i, l.field k E I m ![a, z, T, p, r, c, y, h] i = 0 := by
  have h3 := l.p_balance hk hz ht hh hc he
  subst E I
  unfold regulator at hc
  unfold field
  rw [envz_field]
  intro i
  fin_cases i <;> simp <;> linarith only [hz,ht,hh,hc,hr,h3]

abbrev Triple := ℝ × ℝ × ℝ
abbrev Args := ℝ × Triple
variable (k)

-- Scaled variables are e = (Y-y)/t, a = [EnvZ-D]/t, r = [OmpR]/t.
def yy (q : Args) := Y k-q.1*q.2.1
def hh (q : Args) := (k 8*q.2.2.1*yy k q+q.1^3*l.rev11*q.2.2.1*q.2.2.2) /
    (k 9+k 10+q.1^2*l.growth)
def zz (q : Args) := ((k 0+q.1^2*l.growth)*q.2.2.1+q.1^2*l.growth*l.hh k q)/k 1
def cc (q : Args) := ((k 10+q.1^2*l.growth)*l.hh k q+q.1*l.regulator*yy k q+
    q.1^2*l.rev8*l.zz k q*yy k q-q.1^3*l.rev11*q.2.2.1*q.2.2.2)/k 7
def left (E : ℝ) (q : Args) := E-q.1*(q.2.2.1+l.zz k q+l.cc k q+l.hh k q)
def tt (E : ℝ) (q : Args) := (k 2*l.zz k q+q.1*l.rev5*l.left k E q) /
    (k 3+k 4+q.1^2*(l.growth+l.rev5))
def pp (E : ℝ) (q : Args) := l.left k E q-q.1*l.tt k E q
def residual (E : ℝ) (q : Args) : Triple :=
  let t := q.1
  let e := q.2.1
  let a := q.2.2.1
  let r := q.2.2.2
  (Q k 0*a*e-l.error k (t*a) (t*l.tt k E q) (l.pp k E q) (t*l.cc k q)
      (yy k q) (t*l.hh k q) (t*r),
   k 5*l.pp k E q*r+t^2*l.rev8*l.zz k q*yy k q-(k 6+k 7+t^2*l.growth)*l.cc k q,
   e-(r+l.cc k q+l.hh k q))

def state (E : ℝ) (q : Args) : Fin 8 → ℝ :=
  ![q.1*q.2.2.1,q.1*l.zz k q,q.1*l.tt k E q,l.pp k E q,
    q.1*q.2.2.2,q.1*l.cc k q,yy k q,q.1*l.hh k q]


variable {k} {q : Args}

theorem reconstruct (hk : ∀ i, 0 < k i) (hp : 0 < q.1)
    (h1 : 0 < k 9 + k 10 + q.1 ^ 2 * l.growth)
    (h2 : 0 < k 3 + k 4 + q.1 ^ 2 * (l.growth + l.rev5))
    (ha : 0 < q.2.2.1) (hr : 0 < q.2.2.2)
    (hz : 0 < l.zz k q) (ht : 0 < l.tt k E q) (hpp : 0 < l.pp k E q)
    (hc : 0 < l.cc k q) (hy : 0 < yy k q) (hh : 0 < l.hh k q)
    (heq : l.residual k E q = 0) : l.eqm k E (Y k) (q.1^2) (l.state k E q) := by
  have hh' := (eq_div_iff h1.ne').mp (show l.hh k q = _ from rfl)
  have ht' := (eq_div_iff h2.ne').mp (show l.tt k E q = _ from rfl)
  have hz' := (eq_div_iff (hk 1).ne').mp (show l.zz k q = _ from rfl)
  have hc' := (eq_div_iff (hk 7).ne').mp (show l.cc k q = _ from rfl)
  simp only [residual,Prod.mk_eq_zero,sub_eq_zero] at heq
  obtain ⟨he,hr',hi⟩ := heq
  have hE : q.1*q.2.2.1 + q.1*l.zz k q + q.1*l.tt k E q + l.pp k E q +
      q.1*l.cc k q + q.1*l.hh k q = E := by unfold pp left; ring
  have hI : q.1*q.2.2.2 + q.1*l.cc k q + yy k q + q.1*l.hh k q = Y k := by
    unfold yy
    linear_combination -q.1*hi
  refine ⟨?_,hE,hI,l.assemble hk ?_ ?_ ?_ ?_ ?_ ?_ hE hI⟩
  · intro i; fin_cases i <;> dsimp [state] <;> positivity
  · linear_combination q.1*hz'
  · unfold pp
    linear_combination q.1*ht'
  · linear_combination q.1*hh'
  · linear_combination q.1*hc'
  · linear_combination q.1*hr'
  · rw [show Y k - yy k q = q.1*q.2.1 by unfold yy; ring]
    linear_combination q.1^2*he

theorem zero_slice (E : ℝ) (x : Triple) :
    l.residual k E (0,x) =
      (Q k 0*x.2.1*x.1-l.forcing k E,
       k 5*E*x.2.2-(k 6+k 7)*b k 0*Y k*x.2.1,
       x.1-(x.2.2+alpha k*x.2.1)) := by
  simp [residual,forcing,error,pp,left,cc,hh,yy,alpha,b,H]
  constructor <;> ring


theorem smooth (k : Fin 11 → ℝ) (hk : ∀ i, 0 < k i) (E : ℝ) (x : Triple) :
    ContDiffAt ℝ 2 (l.residual k E) (0, x) ∧
    ContinuousAt (l.zz k) (0,x) ∧ ContinuousAt (l.tt k E) (0,x) ∧
    ContinuousAt (l.pp k E) (0,x) ∧ ContinuousAt (l.cc k) (0,x) ∧
    ContinuousAt (yy k) (0,x) ∧ ContinuousAt (l.hh k) (0,x) := by
  have := hk 3; have := hk 4; have := hk 9; have := hk 10
  have hy : ContDiffAt ℝ 2 (yy k) (0,x) := by unfold yy; fun_prop
  have hh : ContDiffAt ℝ 2 (l.hh k) (0,x) := by
    unfold Loss.hh
    fun_prop (disch := simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul,add_zero]; positivity)
  have hz : ContDiffAt ℝ 2 (l.zz k) (0,x) := by unfold zz; fun_prop
  have hc : ContDiffAt ℝ 2 (l.cc k) (0,x) := by unfold cc; fun_prop
  have hl : ContDiffAt ℝ 2 (l.left k E) (0,x) := by unfold left; fun_prop
  have ht : ContDiffAt ℝ 2 (l.tt k E) (0,x) := by
    unfold tt
    fun_prop (disch := simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul,add_zero]; positivity)
  have hp : ContDiffAt ℝ 2 (l.pp k E) (0,x) := by unfold pp; fun_prop
  refine ⟨?_,hz.continuousAt,ht.continuousAt,hp.continuousAt,hc.continuousAt,
    hy.continuousAt,hh.continuousAt⟩
  unfold residual error
  fun_prop

theorem regular (hk : ∀ i, 0 < k i) (hE : 0 < E) {x : Triple}
    (hx : 0 < x.1) (ha : 0 < x.2.1) :
    (fderiv ℝ (l.residual k E) (0,x) ∘L ContinuousLinearMap.inr ℝ ℝ Triple).IsInvertible := by
  let M := fderiv ℝ (l.residual k E) (0,x) ∘L ContinuousLinearMap.inr ℝ ℝ Triple
  suffices h : Function.Injective M.toLinearMap by
    exact ⟨(LinearEquiv.ofBijective M.toLinearMap
      ⟨h,LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv,rfl⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨u,v,w⟩ h
  let path := fun s : ℝ => (x.1+s*u,x.2.1+s*v,x.2.2+s*w)
  have h0 : path 0 = x := by simp [path]
  have hp : HasDerivAt path (u,v,w) 0 := by
    have lin (a b : ℝ) : HasDerivAt (fun t => a+t*b) b 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
    exact (lin _ _).prodMk ((lin _ _).prodMk (lin _ _))
  have hd := ((l.smooth k hk E x).1.differentiableAt (by norm_num)).hasFDerivAt
  have hs : HasDerivAt (fun s => l.residual k E (0,path s)) (0:Triple) 0 := by
    have ht : HasFDerivAt (l.residual k E) (fderiv ℝ (l.residual k E) (0,x)) (0,path 0) := by
      rw [h0]; exact hd
    have hw := ht.comp_hasDerivAt (f := fun s => ((0:ℝ),path s)) 0
      ((hasDerivAt_const _ _).prodMk hp)
    exact h ▸ hw
  simp only [zero_slice,path] at hs
  have lin (a b : ℝ) : HasDerivAt (fun t => a+t*b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
  have hu := lin x.1 u
  have hv := lin x.2.1 v
  have hw := lin x.2.2 w
  have j1 := (((hv.const_mul (Q k 0)).mul hu).sub_const (l.forcing k E))
  have j2 := (hw.const_mul (k 5*E)).sub (hv.const_mul ((k 6+k 7)*b k 0*Y k))
  have j3 := hu.sub (hw.add (hv.const_mul (alpha k)))
  have hj := (j1.prodMk (j2.prodMk j3)).unique hs
  simp only [Prod.mk_eq_zero,zero_mul,add_zero] at hj
  obtain ⟨e1,e2,e3⟩ := hj
  have hq := Q_pos hk
  have h5 := hk 5
  have hc : 0 < (k 6+k 7)*b k 0*Y k := by
    have := hk 6; have := hk 7; have := hk 8; have := hk 9; have := hk 10; have := Y_pos hk
    unfold b H
    positivity
  have hal := (closed_pos hk).2.1
  have hmul : 0 < Q k 0*(k 5*E*x.1+x.2.1*((k 6+k 7)*b k 0*Y k+k 5*E*alpha k)) :=
    by positivity
  have hval : v = 0 := by
    apply mul_left_cancel₀ hmul.ne'
    linear_combination (k 5*E)*e1 - Q k 0*x.2.1*e2 - (Q k 0*x.2.1*k 5*E)*e3
  subst v
  simp only [mul_zero,sub_zero] at e2
  have : w = 0 := (mul_eq_zero.mp e2).resolve_left (by positivity)
  subst w
  simp at e3
  simp [e3]


def factor (k : Fin 11 → ℝ) (E : ℝ) := alpha k + beta k/E
def coeff (k : Fin 11 → ℝ) (E : ℝ) := l.forcing k E * factor k E / Q k 0

theorem factor_eq (hk : ∀ i, 0 < k i) (he : 0 < E) :
    factor k E / Q k 0 = Y k*(1/k 7+1/k 10+(k 6+k 7)/(k 5*k 7*E)) := by
  have := hk 5; have := hk 7; have := hk 10
  have hh : 0 < H k 0 := by
    have := hk 8; have := hk 9; unfold H; positivity
  simp only [factor,alpha,beta,b,n,Q,g,zero_div,add_zero,zero_mul,one_mul,sub_zero]
  field_simp
  ring

theorem coeff_eq (hk : ∀ i, 0 < k i) (he : 0 < E) :
    l.coeff k E = Y k*(l.sensor k*E+l.regulator*Y k)*
      (1/k 7+1/k 10+(k 6+k 7)/(k 5*k 7*E)) := by
  rw [coeff,mul_div_assoc,factor_eq hk he,forcing]
  ring

theorem basepoint (hk : ∀ i, 0 < k i) (he : 0 < E) (hf : 0 < l.forcing k E) :
    ∃ x : Triple, 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      x.1 = Real.sqrt (l.coeff k E) ∧ l.residual k E (0,x) = 0 := by
  obtain ⟨_,hal,hb⟩ := closed_pos hk
  have hq := Q_pos hk
  have hv : 0 < factor k E := add_pos hal (div_pos hb he)
  have hc : 0 < l.coeff k E := div_pos (mul_pos hf hv) hq
  let e := Real.sqrt (l.coeff k E)
  have h : 0 < e := Real.sqrt_pos.mpr hc
  let a := e/factor k E
  have ha : 0 < a := div_pos h hv
  refine ⟨(e,a,beta k/E*a),h,ha,mul_pos (div_pos hb he) ha,rfl,?_⟩
  rw [zero_slice]
  simp only [Prod.mk_eq_zero,sub_eq_zero]
  refine ⟨?_,?_,?_⟩
  · have hsq : e^2 = l.forcing k E * factor k E / Q k 0 := Real.sq_sqrt hc.le
    unfold a
    field_simp at hsq ⊢
    linarith
  · have := hk 5
    unfold beta n
    simp only [add_zero]
    field_simp
  · have h' : factor k E*a = e := mul_div_cancel₀ _ hv.ne'
    unfold factor at h'
    linarith

theorem joint_branch (hk : ∀ i, 0 < k i) (he : 0 < E) (hf : 0 < l.forcing k E) :
    ∃ ψ : ℝ → ℝ, ψ 0 = Real.sqrt (l.coeff k E) ∧ ContDiffAt ℝ 2 ψ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∃ x,
        l.eqm k E (Y k) (t^2) x ∧ x 6 = Y k-t*ψ t := by
  obtain ⟨x,hx,ha,hr,h0,eq⟩ := l.basepoint hk he hf
  obtain ⟨hc,hz,ht,hp,hhc,hy,hh⟩ := l.smooth k hk E x
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hreg := l.regular hk he hx ha
  let φ := hc.implicitFunction hn hreg
  have hφ : φ 0 = x := hc.implicitFunction_apply_self hn hreg
  have hφc : ContDiffAt ℝ 2 φ 0 := hc.contDiffAt_implicitFunction hn hreg
  have hres : ∀ᶠ t in 𝓝 (0:ℝ), l.residual k E (t,φ t) = 0 :=
    (hc.eventually_apply_implicitFunction hn hreg).mono fun _ h => h.trans eq
  refine ⟨fun t => (φ t).1,(congrArg Prod.fst hφ).trans h0,by fun_prop,?_⟩
  have hmap : Tendsto (fun t => (t,φ t)) (𝓝 0) (𝓝 (0,x)) := by
    rw [← hφ]; exact tendsto_id.prodMk_nhds hφc.continuousAt
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4
  have := hk 7; have := hk 8; have := hk 9; have := hk 10; have := Y_pos hk
  have hz0 : 0 < l.zz k (0,x) := by
    simp only [zz,zero_pow (by norm_num : 2 ≠ 0),
      zero_mul,add_zero]; positivity
  have ht0 : 0 < l.tt k E (0,x) := by
    simp only [tt,zero_mul,zero_pow (by norm_num : 2 ≠ 0),add_zero]; positivity
  have hp0 : 0 < l.pp k E (0,x) := by simpa [pp,left] using he
  have hy0 : 0 < yy k (0,x) := by simpa [yy] using Y_pos hk
  have hh0 : 0 < l.hh k (0,x) := by
    simp only [Loss.hh,zero_pow (by norm_num : 2 ≠ 0),zero_pow (by norm_num : 3 ≠ 0),
      zero_mul,add_zero]; positivity
  have hc0 : 0 < l.cc k (0,x) := by
    simp only [cc,zero_pow (by norm_num : 2 ≠ 0),zero_pow (by norm_num : 3 ≠ 0),
      zero_mul,add_zero,sub_zero]; positivity
  have hden (b d : ℝ) (h : 0 < b) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < b+t^2*d :=
    (show ContinuousAt (fun t : ℝ => b+t^2*d) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using h : 0 < b+(0:ℝ)^2*d))
  have hφ' : Tendsto φ (𝓝 0) (𝓝 x) := by rw [← hφ]; exact hφc.continuousAt
  filter_upwards [hres,hmap.eventually (hz.eventually (lt_mem_nhds hz0)),
    hmap.eventually (ht.eventually (lt_mem_nhds ht0)),
    hmap.eventually (hp.eventually (lt_mem_nhds hp0)),
    hmap.eventually (hhc.eventually (lt_mem_nhds hc0)),
    hmap.eventually (hy.eventually (lt_mem_nhds hy0)),
    hmap.eventually (hh.eventually (lt_mem_nhds hh0)),
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ').eventually
      (lt_mem_nhds ha),
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ').eventually
      (lt_mem_nhds hr),
    hden (k 9+k 10) l.growth (by positivity),
    hden (k 3+k 4) (l.growth+l.rev5) (by positivity)] with t h z T p c y h' a r d1 d2 ht'
  exact ⟨_,l.reconstruct hk ht' d1 d2 a r z T p c y h' h,rfl⟩


theorem joint_law (hk : ∀ i, 0 < k i) (he : 0 < E) (hf : 0 < l.forcing k E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∃ x,
      l.eqm k E (Y k) m x ∧
        |x 6 - (Y k - Real.sqrt (l.coeff k E)*Real.sqrt m)| ≤ C*m := by
  obtain ⟨ψ,h0,hc,hψ⟩ := l.joint_branch hk he hf
  obtain ⟨C,S,hs,hl⟩ := (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith
  have ht : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0)
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [ht.eventually hψ,ht hs] with m h hm hp
  obtain ⟨x,hx,hy⟩ := h (Real.sqrt_pos.mpr hp)
  rw [Real.sq_sqrt hp.le] at hx
  refine ⟨x,hx,?_⟩
  have hh := hl.dist_le_mul _ hm 0 (mem_of_mem_nhds hs)
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (Real.sqrt_nonneg m),h0] at hh
  rw [hy,show Y k-Real.sqrt m*ψ (Real.sqrt m) -
      (Y k-Real.sqrt (l.coeff k E)*Real.sqrt m) =
      -(Real.sqrt m*(ψ (Real.sqrt m)-Real.sqrt (l.coeff k E))) by ring,
      abs_neg,abs_mul,abs_of_nonneg (Real.sqrt_nonneg m)]
  exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg m)).trans_eq
    (by rw [mul_left_comm,← sq,Real.sq_sqrt hp.le])

/-- Two abundances identify exactly two combinations of perturbations when k is known. -/
theorem identifiable (l' : Loss) (hk : ∀ i, 0 < k i) {F : ℝ}
    (he : 0 < E) (hF : 0 < F) (hne : E ≠ F) :
    (l.coeff k E = l'.coeff k E ∧ l.coeff k F = l'.coeff k F) ↔
    (l.sensor k = l'.sensor k ∧ l.regulator = l'.regulator) := by
  have h (x : ℝ) (hx : 0 < x) : l.coeff k x = l'.coeff k x ↔
      l.sensor k*x+l.regulator*Y k = l'.sensor k*x+l'.regulator*Y k := by
    obtain ⟨_,ha,hb⟩ := closed_pos hk
    have hf : 0 < factor k x := add_pos ha (div_pos hb hx)
    rw [coeff,coeff,div_left_inj₀ (Q_pos hk).ne',mul_left_inj' hf.ne']
    rfl
  rw [h E he,h F hF]
  constructor
  · rintro ⟨a,b⟩
    have eq : l.sensor k = l'.sensor k := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
      linarith
    rw [eq] at a
    exact ⟨eq,mul_right_cancel₀ (Y_pos hk).ne' (add_left_cancel a)⟩
  · rintro ⟨a,b⟩
    rw [a,b]
    exact ⟨rfl,rfl⟩

/-- A change in the forward binding rate can conceal a second loss mechanism. -/
theorem ambiguity (he : 0 < E) :
    let k₁ : Fin 11 → ℝ := fun _ => 1
    let k₂ : Fin 11 → ℝ := ![1,1,1,1,1,1/2,1,1,1,1,1]
    let mixed : Loss := ⟨1,1,0,0,0⟩
    let pureGrowth : Loss := ⟨1,0,0,0,0⟩
    Y k₁ = Y k₂ ∧ mixed.coeff k₁ E = pureGrowth.coeff k₂ E := by
  dsimp only
  have hk : ∀ i, 0 < (![1,1,1,1,1,1/2,1,1,1,1,1] : Fin 11 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  rw [coeff_eq _ (fun _ => zero_lt_one) he,coeff_eq _ hk he]
  norm_num [sensor,regulator,Y,envzACRValue]
  field_simp


def u (k : Fin 11 → ℝ) := 1/k 7+1/k 10
def v (k : Fin 11 → ℝ) := (k 6+k 7)/(k 5*k 7)

theorem difference (hk : ∀ i, 0 < k i) {F : ℝ} (he : 0 < E) (hf : 0 < F) :
    l.coeff k F - l.coeff k E = Y k * (F - E)*
      (l.sensor k * u k - l.regulator * Y k * v k / (E * F)) := by
  rw [l.coeff_eq hk he, l.coeff_eq hk hf]
  unfold u v
  have := hk 5; have := hk 7; have := hk 10
  field_simp
  ring

theorem opposite (hk : ∀ i, 0 < k i) {F : ℝ} (he : 0 < E) (hef : E < F) :
    ((0 < l.sensor k ∧ l.regulator = 0) → l.coeff k E < l.coeff k F) ∧
    ((l.sensor k = 0 ∧ 0 < l.regulator) → l.coeff k F < l.coeff k E) := by
  have := hk 5; have := hk 6; have := hk 7; have := hk 10
  have hy := Y_pos hk
  have hs := he.trans hef
  have h := mul_pos hy (sub_pos.mpr hef)
  constructor
  · rintro ⟨ha,hb⟩
    rw [← sub_pos,l.difference hk he hs,hb,zero_mul,zero_mul,zero_div,sub_zero]
    exact mul_pos h (by unfold u; positivity)
  · rintro ⟨ha,hb⟩
    rw [← sub_neg,l.difference hk he hs,ha,zero_mul,zero_sub]
    exact mul_neg_of_pos_of_neg h (neg_neg_of_pos (by unfold v; positivity))

/-- Strict leading-order optimum when both contributions are present. -/
theorem mixed_optimum (hk : ∀ i, 0 < k i) (hs : 0 < l.sensor k) (hr : 0 < l.regulator) :
    let L := Real.sqrt (l.regulator * Y k * v k / (l.sensor k * u k))
    0 < L ∧ ∀ E : ℝ, 0 < E → E ≠ L → l.coeff k L < l.coeff k E := by
  have := hk 5; have := hk 6; have := hk 7; have := hk 10
  have hy := Y_pos hk
  have hu : 0 < u k := by unfold u; positivity
  have hv : 0 < v k := by unfold v; positivity
  intro L
  have hl : 0 < L := by unfold L; positivity
  have hsq : L^2*(l.sensor k*u k) = l.regulator*Y k*v k := by
    unfold L
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  refine ⟨hl,?_⟩
  intro x hx hne
  rw [← sub_pos,l.difference hk hl hx,← hsq,
    show Y k*(x-L)*(l.sensor k*u k-L^2*(l.sensor k*u k)/(L*x)) =
      Y k*l.sensor k*u k*(x-L)^2/x by field_simp]
  exact div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hx

end Loss
end LeanTheory.CRN.Design.Growth
