/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyProjection

/-! # Trapping free output near the set point without a bound on transfer binding -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R B q : ℝ} {S : Set State}

/-- Lower bounds for W and its comparison with free regulator. -/
theorem comparison (hk : ∀ i, 0 < k i) (x : State) (hn : ∀ i, 0 ≤ x i)
    (hx : envzCons x = ![E, R]) :
    R - x 6 ≤ W k x ∧ W k x ≤ x 4 + Cut.factor k * E := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  constructor
  · linarith only [hr,(lower hk x hn).2,hn 0,hn 1,mul_nonneg ht.le (hn 2)]
  have hτ : τ k ≤ 1 := by
    rw [τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  rw [← he]
  unfold W Cut.factor
  linarith only [mul_nonneg hb.le (hn 0),mul_nonneg (add_pos ha hb).le
    (add_nonneg (add_nonneg (hn 1) (hn 2)) (hn 5)),
    mul_nonneg (show 0 ≤ 1 + ratio k + β k by positivity) (hn 3),
    mul_le_mul_of_nonneg_right hτ (hn 2)]

/-- At zero growth both extrema of W force y to be the set point. -/
theorem closed_range (hk : ∀ i, 0 < k i) (hE : 0 < E)
    (hS : Core k 0 E R S) (hb : ∀ z ∈ S, 0 < W k z) (x : State) (hx : x ∈ S) :
    |x 6 - Growth.Y k| ≤ Cut.factor k * E := by
  have hu := (Cut.acceptor hk hE le_rfl hS (fun _ => hb) x hx).2
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ (continuous_W k).continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have der := W_deriv (k := k) g _ 0 (hasDerivAt_pi.mp (dg 0))
  rw [hg,drift hk,zero_mul,add_zero] at der
  have hloc : IsLocalMax (fun t => W k (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact hmax (hcl t)
  have he := (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero der)).resolve_left
    (mul_pos (coeff hk).2.2.2 (Core.adp hk hE hS z hz (hb z hz))).ne'
  have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun (hS.totals _ hz) 1
  rw [abs_le]
  constructor <;> linarith only [hu,hr,he,hS.nonneg _ hz 5,hS.nonneg _ hz 7,
    show W k x ≤ W k z from hmax hx,
    (comparison hk x (hS.nonneg _ hx) (hS.totals _ hx)).1,
    (comparison hk z (hS.nonneg _ hz) (hS.totals _ hz)).2]

/-- A closed-system criterion independent of both regulator total and
all transfer association speeds. -/
theorem closed_global (hk : ∀ i, 0 < k i) (hE : 0 < E) (hs : Growth.Y k < R)
    (b : Budget k q) (h : margin k E (Cut.factor k * E) q) : Cut.ClassGlobal k 0 E R := by
  have hr := (Growth.Y_pos hk).trans hs
  apply Cut.class_global hk hE hr le_rfl (fun _ => hs)
  intro S hS hb
  exact collapse hk hE hr le_rfl b hS (closed_range hk hE hS (hb rfl)) h hb

/-- Mean passage times to the ADP-bound form at a fixed lower bound
on the pseudo-first-order transfer association rate. -/
structure Passage (k : Fin 11 → ℝ) (L : ℝ) where
  a : ℝ
  t : ℝ
  p : ℝ
  c : ℝ
  h : ℝ
  pos : 0 < a ∧ 0 < t ∧ 0 < p ∧ 0 < c ∧ 0 < h
  fromFree : k 1 * a = 1 + k 2 * (t - a)
  fromATP : (k 3 + k 4) * (t - a) = 1 + k 4 * (p - a)
  fromDonor : L * (p - c) = 1
  fromTransfer : k 7 * (c - a) = 1 + k 6 * (p - c)
  fromRemoval : (k 9 + k 10) * h = 1

variable {L : ℝ}

def passage (hk : ∀ i, 0 < k i) (hl : 0 < L) : Passage k L := by
  let u := 1 / L
  let v := (1 + k 6 * u) / k 7
  let w := (1 + k 4 * (v + u)) / (k 3 + k 4)
  let a := (1 + k 2 * w) / k 1
  have h₁ := hk 1
  have h₂ := hk 2
  have h₄ := hk 4
  have h₆ := hk 6
  have h₇ := hk 7
  have h₉ := add_pos (hk 9) (hk 10)
  have h₃ := add_pos (hk 3) h₄
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hw : 0 < w := div_pos (by positivity) h₃
  have ha : 0 < a := div_pos (by positivity) h₁
  refine ⟨a,a+w,a+v+u,a+v,1 / (k 9 + k 10),
    ⟨ha,by positivity,by positivity,by positivity,div_pos zero_lt_one h₉⟩,?_,?_,?_,?_,?_⟩
  · rw [add_sub_cancel_left]
    exact mul_div_cancel₀ _ h₁.ne'
  · rw [add_sub_cancel_left,show a + v + u - a = v + u by ring]
    exact mul_div_cancel₀ _ h₃.ne'
  · rw [add_sub_cancel_left]
    exact mul_div_cancel₀ _ hl.ne'
  · rw [add_sub_cancel_left,add_sub_cancel_left]
    exact mul_div_cancel₀ _ h₇.ne'
  exact mul_div_cancel₀ _ h₉.ne'


namespace Passage

variable (w : Passage k L)

def G (x : State) := w.a * x 1 + w.t * x 2 + w.p * x 3 + w.c * x 5 + w.h * x 7
def M := w.a + w.t + w.p + w.c + w.h
def N := 1 + k 0 * w.a + k 8 * Growth.Y k * w.h

theorem bounds (x : State) (hn : ∀ i, 0 ≤ x i) (ht : envzCons x = ![E, R]) :
    0 ≤ w.G x ∧ w.G x ≤ w.M * E := by
  obtain ⟨ha,ht',hp,hc,hh⟩ := w.pos
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
  have h (i) (hi : i ≠ 4) (hj : i ≠ 6) : x i ≤ E := by
    fin_cases i <;> first | contradiction |
      (simp; linarith only [he,hn 0,hn 1,hn 2,hn 3,hn 5,hn 7])
  unfold G M
  constructor
  · linarith only [mul_nonneg ha.le (hn 1),mul_nonneg ht'.le (hn 2),
      mul_nonneg hp.le (hn 3),mul_nonneg hc.le (hn 5),mul_nonneg hh.le (hn 7)]
  linarith only [mul_le_mul_of_nonneg_left (h 1 (by norm_num) (by norm_num)) ha.le,
    mul_le_mul_of_nonneg_left (h 2 (by norm_num) (by norm_num)) ht'.le,
    mul_le_mul_of_nonneg_left (h 3 (by norm_num) (by norm_num)) hp.le,
    mul_le_mul_of_nonneg_left (h 5 (by norm_num) (by norm_num)) hc.le,
    mul_le_mul_of_nonneg_left (h 7 (by norm_num) (by norm_num)) hh.le]

theorem drift_le (hk : ∀ i, 0 < k i) (hl : 0 < L) (hm : 0 ≤ m)
    (x : State) (hn : ∀ i, 0 ≤ x i) (ht : envzCons x = ![E, R])
    (hr : L ≤ k 5 * x 4) (hy : x 6 ≤ Growth.Y k) :
    w.G (velocity k m E R x) ≤ -E + w.N * x 0 + m * E * w.a := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
  have hpc : 0 < w.p - w.c := pos_of_mul_pos_right (w.fromDonor.symm ▸ zero_lt_one) hl.le
  have hu := mul_le_mul_of_nonneg_right hr (mul_nonneg hpc.le (hn 3))
  have hv := mul_le_mul_of_nonneg_right hy
    (mul_nonneg (mul_pos (hk 8) w.pos.2.2.2.2).le (hn 0))
  have hb := mul_nonneg hm (w.bounds x hn ht).1
  unfold G at hb
  norm_num [G,N,velocity,envz_field]
  linarith only [he,hu,hv,hb,congrArg (fun z => z * x 1) w.fromFree,
    congrArg (fun z => z * x 2) w.fromATP,congrArg (fun z => z * x 3) w.fromDonor,
    congrArg (fun z => z * x 5) w.fromTransfer,congrArg (fun z => z * x 7) w.fromRemoval]

theorem derivative {u : ℝ → State} {v : State} {t : ℝ} (h : HasDerivAt u v t) :
    HasDerivAt (fun s => w.G (u s)) (w.G v) t := by
  have hn := hasDerivAt_pi.mp h
  exact (((((hn 1).const_mul w.a).add ((hn 2).const_mul w.t)).add
    ((hn 3).const_mul w.p)).add ((hn 5).const_mul w.c)).add ((hn 7).const_mul w.h)

variable {ε : ℝ}

/-- Checkable conditions for a lower bound on the free phosphorylated output.
The dilution budget is proportional to sensor abundance. -/
structure Test (k : Fin 11 → ℝ) (L : ℝ) (w : Passage k L) (E R B m ε : ℝ) : Prop where
  rate : 0 < L
  width : 0 < B
  step : 0 < ε
  acceptor : L ≤ k 5 * (B / 4)
  regulator : Growth.Y k - B / 4 ≤ R
  sensor : (Cut.factor k + ε * w.M) * E ≤ B / 2
  tilt : ε * w.N ≤ k 8 * β k * (B / 2)
  growth : m * (E + Growth.Y k + ε * E * w.a) < ε * E

theorem trap (hk : ∀ i, 0 < k i) (hE : 0 < E) (hm : 0 ≤ m)
    (h : Test k L w E R B m ε) (hS : Core k m E R S)
    (hb : m = 0 → ∀ z ∈ S, 0 < W k z) (x : State) (hx : x ∈ S) :
    |x 6 - Growth.Y k| ≤ B := by
  let V := fun u => W k u + ε * w.G u
  have cv : Continuous V := by unfold V W G; fun_prop
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ cv.continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have he : IsLocalMax (fun t => V (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact hmax (hcl t)
  have der := he.hasDerivAt_eq_zero ((W_deriv g _ 0 (hasDerivAt_pi.mp (dg 0))).add
    ((w.derivative (dg 0)).const_mul ε))
  rw [hg,drift hk] at der
  have hn := hS.nonneg z hz
  have ht := hS.totals z hz
  have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun ht 1
  have hu := (comparison hk z hn ht).2
  have hv := w.bounds z hn ht
  have hl : R - x 6 ≤ V z := by
    apply le_trans _ (show V x ≤ V z from hmax hx)
    exact (comparison hk _ (hS.nonneg x hx) (hS.totals _ hx)).1.trans
      (le_add_of_nonneg_right (mul_nonneg h.step.le
        (w.bounds x (hS.nonneg x hx) (hS.totals _ hx)).1))
  unfold V at hl
  rw [abs_le]
  constructor
  · by_contra! hh
    have hp := mul_le_mul_of_nonneg_left hv.2 h.step.le
    have h₄ : B / 4 ≤ z 4 := by linarith only [hh,hl,hu,hp,h.regulator,h.sensor]
    have h₆ : z 6 ≤ Growth.Y k - B / 2 := by
      linarith only [hh,hl,hu,hp,h.sensor,hr,hn 5,hn 7]
    have hW : E + R - W k z ≤ E + Growth.Y k := by
      linarith only [hl,hh,hp,h.sensor,h.width,mul_pos (Cut.factor_pos hk) hE]
    have hG := w.drift_le hk h.rate hm z hn ht
      (h.acceptor.trans (mul_le_mul_of_nonneg_left h₄ (hk 5).le)) (by linarith [h.width])
    linarith only [der,h.growth,mul_le_mul_of_nonneg_left hG h.step.le,
      mul_le_mul_of_nonneg_left hW hm,mul_le_mul_of_nonneg_right h.tilt (hn 0),
      mul_le_mul_of_nonneg_right h₆ (mul_nonneg (coeff hk).2.2.2.le (hn 0))]
  have hM : 0 ≤ w.M := by
    obtain ⟨ha,ht,hp,hc,hh⟩ := w.pos
    unfold M
    positivity
  linarith only [(Cut.acceptor hk hE hm hS hb x hx).2,h.sensor,h.width,
    mul_nonneg (mul_nonneg h.step.le hM) hE.le]

theorem global_test (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (hs : m = 0 → Growth.Y k < R) (b : Budget k q) (hc : margin k E B q)
    (h : Test k L w E R B m ε) : Cut.ClassGlobal k m E R := by
  apply Cut.class_global hk hE hR hm hs
  intro S hS hb
  exact collapse hk hE hR hm b hS (w.trap hk hE hm h hS hb) hc hb

end Passage
end LeanTheory.CRN.Design.Critical.Copy
