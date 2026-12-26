/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenFreeContrast

/-! # Compensating removal by a new residual weight -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- Reweight the complex to remove its deviation from the catalytic
flux. The only sensor displacement left there is that of the whole ADP pool. -/
theorem BalanceRow.removal_row (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      w * outside y = m * (productPool y + (y 3 + y 5)) + b * k 8 * (y 0 + y 7) * y 6 ∧
      ∀ u : State, u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E →
      residual θ j l b (velocity k m E R u) =
        -(w * obs y 0 u) + θ * j * k 5 * u 3 * (u 4 - y 4) -
        m * (obs y 3 u + obs y 4 u) -
        b * k 8 * (u 0 * (u 6 - y 6) + y 6 * obs y 0 u) := by
  let Q := k 9 + k 10 + m
  let b := k 10 / (Q + k 8 * y 6)
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have hL := add_pos hQ (mul_pos (hk 8) (hy.1 6))
  have hb : b * (Q + k 8 * y 6) = k 10 := div_mul_cancel₀ _ hL.ne'
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hrow := q.output (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,
    show residual θ j l β 0 = 0 by simp [residual]] at hrow
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hf : w * outside y = m * (productPool y + (y 3 + y 5)) +
      b * k 8 * (y 0 + y 7) * y 6 := by
    unfold Q at hb
    unfold outside productPool
    linarith only [hrow,congrArg (fun t => β*t) h₇,congrArg (fun t => b*t) h₇,
      congrArg (fun t => t*y 7) hb,congrArg (fun t => t*y 7) q.be]
  refine ⟨b,div_pos (hk 10) hL,(div_le_one hL).mpr ?_,hf,?_⟩
  · unfold Q
    linarith only [hk 9,hm,mul_pos (hk 8) (hy.1 6)]
  intro u hu
  have hid : residual θ j l b (velocity k m E R u) =
      residual θ j l β (velocity k m E R u) + (β-b)*velocity k m E R u 7 := by
    unfold residual
    ring
  rw [hid,q.output]
  unfold Q at hb
  unfold outside productPool at hf
  norm_num [velocity,envz_field,obs,Filters.read]
  linarith only [hf,congrArg (fun t => t*u 7) hb,congrArg (fun t => t*u 7) q.be,
    congrArg (fun t => w*t) he,congrArg (fun t => w*t) hu]

/-- The signed gap permits a different residual weight. -/
theorem BalanceRow.tilted_gap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hB : 0 < B) (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B))
    (hV : E * (M 4 + M 5) / y 4 ≤ E * B) (hH : M 6 ≤ 0.37 * (E * B))
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    {x : State} (hx : x ∈ S) {a : ℝ} (ha : |a| = 1)
    (hW : (y 4 - (6.12 - 2 * θ) * E) * B ≤ a * (residual θ j l b x - residual θ j l b y)) :
    ∃ z ∈ S, a * (mixed n γ θ j l x - mixed n γ θ j l z) ≤ -((12.8 + 2 * θ) * E * B) ∧
      (a = 1 → 0.83 * y 0 ≤ z 0 + z 7) := by
  let L := balancedRow n γ θ j l β s δ
  let D := E * B
  have hD : 0 ≤ D := mul_nonneg hE.le hB.le
  let Z := mixed n γ θ j l
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hr' : 22.17 * E + 0.37 * δ * E + 0.37 * |δ-b| * E ≤ y 4 := by
    rw [abs_eq_max_neg]
    rcases le_total (δ-b) (-(δ-b)) with hi|hi
    · rw [max_eq_right hi]
      linarith only [he,ht,hp,hr,hE,mul_le_mul_of_nonneg_right hb₁ hE.le,
        hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
    rw [max_eq_left hi]
    linarith only [mul_pos hb hE,q.weight_cap hk hm hE hy hr hp ho,he,ht,hp,hr,hE,
      hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have aux (v : ℝ) : a*v ≤ |v| := by
    simpa only [abs_mul,ha,one_mul] using le_abs_self (a*v)
  have h₆ : a * ((δ-b) * obs y 6 x) ≤ |δ-b| * M 6 := by
    apply (aux _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((h 6).bound x hx) (abs_nonneg _)
  have hid : L x - L y = residual θ j l b x - residual θ j l b y +
      (1-s)*(Z x - Z y) - (δ-b)*obs y 6 x := by
    norm_num [L,balancedRow,residual,Z,obs,Filters.read]
    ring
  obtain ⟨v,hv',hle,hstat⟩ := peak_linear hS hx (fun t => a * L t)
    (by unfold L balancedRow residual mixed; fun_prop) (by
      intro g z h'
      have hz := hasDerivAt_pi.mp h'
      have h₁ := (((((hz 6).add (hz 7)).sub ((hz 7).const_mul β)).add
        (((hz 3).add (hz 5)).const_mul (1-θ))).add ((hz 5).const_mul (θ*j))).add
        ((hz 2).const_mul l)
      have h₂ := (((((hz 3).add (hz 5)).sub ((hz 5).const_mul j)).const_mul θ).add
        ((hz 2).const_mul (γ-l))).sub (((hz 0).add (hz 7)).const_mul n)
      exact ((h₁.add (h₂.const_mul (1-s))).add ((hz 7).const_mul (β-δ))).const_mul a)
  have ha' : a ≠ 0 := abs_pos.mp (by linarith only [ha])
  have hs' := (mul_eq_zero.mp hstat).resolve_left ha'
  obtain ⟨hP,hR⟩ := contrast_data hm hy hS h
  have hv := q.contrast_stationary hk hm hy hS h hP hR hV hX hY
    (by linarith only [hH,mul_pos hE hB]) hv' hs'
  have hgap : (1-s) * (a * (Z x - Z v)) ≤ -((12.8 + 2 * θ) * E * B) := by
    unfold D at *
    linarith only [hD,hle,congrArg (fun t => a*t) hid,h₆,hW,
      mul_le_mul_of_nonneg_left hH q.hd,mul_le_mul_of_nonneg_right hr' hB.le,
      mul_le_mul_of_nonneg_left hH (abs_nonneg (δ-b)),
      aux (L v - L y - (1-s)*(Z v - Z y)),hv]
  have hgap' : a * (Z x - Z v) ≤ -((12.8 + 2 * θ) * E * B) := by
    by_contra! hg
    have hpos := mul_pos (mul_pos (show 0 < 12.8 + 2 * θ by linarith only [q.ht]) hE) hB
    rcases (sub_nonneg.mpr q.s1).eq_or_lt with h'|h'
    · rw [← h',zero_mul] at hgap
      linarith only [hgap,hpos]
    linarith only [hgap,mul_lt_mul_of_pos_left hg h',
      mul_nonneg q.hs hpos.le]
  by_cases heq : a = 1
  · obtain ⟨z,hz,hmax,hstock⟩ := q.signed_top hk hm hE hy hS hr hp ho hx
    refine ⟨z,hz,?_,fun _ => hstock⟩
    change a * (Z x - Z z) ≤ _
    rw [heq] at hgap' ⊢
    linarith only [hgap',show Z v ≤ Z z from hmax v hv']
  exact ⟨v,hv',hgap',fun he => (heq he).elim⟩

/-- Use the improved complex peak at the signed regulator comparison. -/
theorem BalanceRow.tilted_input (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hX : M 0 ≤ D) (hY : M 3 ≤ 2 * D) (hC : M 5 ≤ 3 * D)
    (hH : M 6 ≤ 0.30 * D) (hj : j * M 5 ≤ 0.75 * D) :
    E * (3 * D + M 5 + 2 * ((1-θ)*M 3 + θ*j*M 5 + l*M 2 + δ*M 6)) ≤
      0.535 * y 4 * D := by
  have hD := (h 0).pos.trans hX
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hi : (1-θ)*M 3 + θ*j*M 5 + l*M 2 ≤ 2.75 * D := by
    linarith only [q.atp_quarter hk hm hy hS h hX hY,
      mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left hj q.ht,mul_nonneg q.ht hD]
  have hc : 11.5 * E + 0.60 * δ * E ≤ 0.535 * y 4 := by
    linarith only [q.weight_cap hk hm hE hy hr hp ho,he,ht,hp,hr,hE,
      hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  linarith only [mul_le_mul_of_nonneg_right hc hD,
    mul_le_mul_of_nonneg_left hi hE.le,mul_le_mul_of_nonneg_left hC hE.le,
    mul_le_mul_of_nonneg_left hH (mul_nonneg hE.le q.hd)]

/-- Only at a stationary mixed maximum do we need a bound on free donor.
There is no comparison loss from moving to a different point of the core. -/
theorem BalanceRow.top_donor (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (ha : y 7 ≤ 0.0625 * y 0)
    {u : State} (hu : u ∈ S) (hs : mixed n γ θ j l (velocity k m E R u) = 0)
    (hmax : ∀ z ∈ S, mixed n γ θ j l z ≤ mixed n γ θ j l u) :
    u 3 ≤ 1.281 * outside y := by
  have hn₀ := q.hn₀
  have nu := hS.nonneg u hu
  have eu : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have ey : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun (equilibrium_totals hm y hy.2) 0
  have hfloor := q.mixed_floor hk hm hE hy hS hr hp ho hu hmax
  have h0 := q.stock (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show mixed n γ θ j l 0 = 0 by
    simp [mixed]] at h0
  rw [q.stock] at hs
  let D := y 1 + y 2 + y 3 + y 5
  let A := u 1 + u 2 + u 3 + u 5
  have hD : 0 < D := add_pos (add_pos (add_pos (hy.1 1) (hy.1 2)) (hy.1 3)) (hy.1 5)
  have hb : n * (k 0 + m) * y 0 ≤ w * D := by
    unfold D
    linarith only [h0,mul_pos (mul_pos hn₀ hm) (hy.1 7)]
  have hu₀ : u 3 ≤ A := by unfold A; linarith only [nu 1,nu 2,nu 5]
  have hq : θ * j * k 5 * y 4 ≤ w := by
    linarith only [q.wu,mul_nonneg q.ht hm.le]
  have hc : 0.83 * w * A ≤ n * (k 0 + m) * (u 0 + u 7) := by
    unfold A at *
    linarith only [hs,mul_le_mul_of_nonneg_left hfloor
      (mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (nu 3)),
      mul_le_mul_of_nonneg_right hq (nu 3),mul_le_mul_of_nonneg_left hu₀ q.hw.le,
      mul_nonneg (mul_pos hn₀ (hk 0)).le (nu 7)]
  apply hu₀.trans
  have h₁ : u 0 + u 7 ≤ 1.0625 * y 0 ∨ A ≤ D := by
    unfold D A
    by_cases h : u 0 + u 7 ≤ 1.0625 * y 0
    · exact Or.inl h
    exact Or.inr (by linarith only [ha,h,eu,ey])
  change A ≤ 1.281 * D
  rcases h₁ with h₁|h₁
  · apply le_of_mul_le_mul_left _ q.hw
    linarith only [hb,hc,mul_le_mul_of_nonneg_left h₁ (mul_pos hn₀ (add_pos (hk 0) hm)).le,
      mul_pos q.hw hD]
  linarith only [h₁,hD]

/-- At a large weighted residual, only the signed stock and a
one-sided free sensor floor are needed. -/
theorem BalanceRow.tilted_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hT : M 2 ≤ 3 * (E * B))
    (hp' : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hh : y 7 ≤ 0.0625 * y 0)
    (hB : 0 < B)
    (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    (hV : E * (M 4 + M 5) / y 4 ≤ E * B)
    (hH : n * M 6 ≤ 0.293 * n * y 0 * B + 3.05 * E * B)
    (h₆ : M 6 ≤ 0.37 * (E * B))
    (hsmall : M 6 ≤ 1.612 * y 0 * B) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ 1)
    {u : State} (hu : u ∈ S) {a : ℝ} (hs : |a| = 1)
    (hW : (y 4 - (6.12 - 2 * θ) * E) * B ≤ a * (residual θ j l b u - residual θ j l b y)) :
    E * (-(a * obs y 0 u)) ≤ 0.76 * y 0 * outside y * B ∧
      (a = 1 → (0.7675 - 0.293 * B) * y 0 ≤ u 0 ∨ 0.62 * y 0 ≤ u 0) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have ha := hy.1 0
  have ha' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  let G := outside y
  have hG : 0 < G := add_pos (add_pos (add_pos (hy.1 1) (hy.1 2)) (hy.1 3)) (hy.1 5)
  have hn₀ := q.hn₀
  have hP (v) (hv : v ∈ S) (hv₀ : 0 < obs y 0 v) : v 3 ≤ 1.281 * G := by
    have ev : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E := congrFun (hS.totals v hv) 0
    norm_num [obs,Filters.read] at hv₀
    unfold G outside at *
    linarith only [hv₀,ev,he,hG,hS.nonneg v hv 1,hS.nonneg v hv 2,hS.nonneg v hv 5]
  let D := E * B
  have hD : 0 ≤ D := (mul_pos hE hB).le
  obtain ⟨z,hz,hgap,hstock⟩ := q.tilted_gap hk hm hE hy hS h hr hp' ho hB
    hX hY hV h₆ hb₀ hb₁ hu hs hW
  have hi := q.contrast_mixed hk hm hy hS h hV hX hY h₆ hP
    (fun _ hv hs hmax _ => q.top_donor hk hm hE hy hS hr hp' ho hh hv hs hmax) hz
    (by positivity)
  dsimp only at hi
  have hb := q.contrast_input hk hm hE hy hr hp' ho hD h₆
  let K := θ * (M 3 + j * M 5) + (γ-l) * M 2
  have hK : K ≤ (3 + 2.75 * θ) * E * B := by
    unfold K
    linarith only [hT,mul_le_mul_of_nonneg_left hY q.ht,mul_le_mul_of_nonneg_left hj q.ht,
      mul_le_mul_of_nonneg_right q.g1 (h 2).pos,
      mul_nonneg q.hl (h 2).pos]
  have haux : -(a * (mixed n γ θ j l u - mixed n γ θ j l y + n * obs y 0 u)) ≤ K := by
    apply (neg_le_abs _).trans
    rw [abs_mul,hs,one_mul]
    exact (q.split_cost h hu).1
  have ha₁ : a * (mixed n γ θ j l z - mixed n γ θ j l y) ≤
      |mixed n γ θ j l z - mixed n γ θ j l y| := by
    simpa only [abs_mul,hs,one_mul] using le_abs_self (a *
      (mixed n γ θ j l z - mixed n γ θ j l y))
  let L := w + n * (k 0 + m)
  have hL : 0 < L := add_pos q.hw (mul_pos hn₀ (add_pos (hk 0) hm))
  have hmixed : L * E * (n * (-(a * obs y 0 u)) + 3.3 * E * B) ≤
      n * (E * n * k 0 * M 6 + 0.322 * w * 1.281 * G * D) := by
    apply le_of_mul_le_mul_left _ (hy.1 4)
    have hz : n * (-(a * obs y 0 u)) + 3.3 * E * B ≤
        |mixed n γ θ j l z - mixed n γ θ j l y| - K := by
      unfold K at *
      linarith only [mul_pos hE hB,hK,hgap,haux,ha₁,
        mul_le_mul_of_nonneg_right q.t1 (mul_pos hE hB).le]
    have ha := mul_le_mul_of_nonneg_left hz (mul_pos (mul_pos (hy.1 4) hL) hE).le
    unfold K L D at *
    linarith only [mul_le_mul_of_nonneg_left hi hE.le,ha,
      mul_le_mul_of_nonneg_left hb (mul_pos (mul_pos hn₀ q.hw) hG).le]
  have hw : w * E ≤ L * (y 0 + y 7) := by
    have h₀ := q.stock (E := E) (R := R) y
    rw [show velocity k m E R y = 0 from funext hy.2,
      show mixed n γ θ j l 0 = 0 by simp [mixed]] at h₀
    unfold L
    linarith only [h₀,congrArg (fun t => w*t) he,mul_pos (mul_pos hn₀ (hk 0)) (hy.1 7)]
  have hw' : E * n * k 0 ≤ 1.07 * L * G := by
    have h₀ := q.stock (E := E) (R := R) y
    rw [show velocity k m E R y = 0 from funext hy.2,
      show mixed n γ θ j l 0 = 0 by simp [mixed]] at h₀
    have hi : y 7 ≤ 0.0625 * E := by linarith only [hh,ha']
    unfold L G outside
    linarith only [h₀,congrArg (fun t => n*k 0*t) he,congrArg (fun t => n*m*t) he,
      mul_le_mul_of_nonneg_left hi (mul_pos hn₀ (hk 0)).le,mul_pos (mul_pos hn₀ hm) hE,
      mul_pos (mul_pos hn₀ (hk 0)) hE]
  have hge : G ≤ E := by unfold G outside; linarith only [he,ha,hy.1 7]
  have hZ : E * (n * (-(a * obs y 0 u))) ≤ 0.76 * n * y 0 * G * B := by
    apply le_of_mul_le_mul_left _ hL
    unfold D at hmixed
    have hu := mul_le_mul_of_nonneg_right hw' (h 6).pos
    have hh' := mul_le_mul_of_nonneg_left hH (mul_pos hL hG).le
    have hv' := mul_le_mul_of_nonneg_right hw (mul_nonneg hG.le hB.le)
    have hk' := mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_pos hL hG).le hB.le)
    linarith only [hmixed,mul_le_mul_of_nonneg_left hu hn₀.le,hh',
      mul_le_mul_of_nonneg_left hv' hn₀.le,mul_le_mul_of_nonneg_left hk' hn₀.le,
      mul_pos (mul_pos (mul_pos (mul_pos hn₀ hL) ha) hG) hB,
      mul_le_mul_of_nonneg_right hge (mul_pos (mul_pos hL hE) hB).le,
      mul_pos (mul_pos (mul_pos hL hE) hE) hB]
  have hg : E * (-(a * obs y 0 u)) ≤ 0.76 * y 0 * G * B := by
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [hZ,mul_pos (mul_pos hE hE) hB]
  refine ⟨hg,?_⟩
  intro hsign
  rw [hsign,one_mul] at hg hgap
  have hu₇ := (le_abs_self _).trans ((h 6).bound u hu)
  norm_num [obs,Filters.read] at hu₇
  rcases le_total B 0.15 with hlow|hlarge
  · right
    have hi : -(obs y 0 u) ≤ 0.123 * y 0 := by
      apply le_of_mul_le_mul_left _ hE
      linarith only [hg,mul_le_mul_of_nonneg_left hlow (mul_pos ha hE).le,
        mul_le_mul_of_nonneg_right hge (mul_pos ha hB).le,mul_pos ha hE]
    norm_num [obs,Filters.read] at hi
    linarith only [hi,hu₇,ha,hsmall,mul_pos ha hB,mul_le_mul_of_nonneg_left hlow ha.le]
  left
  have ez : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
  have nz := hS.nonneg z hz
  have hi : n * (z 0 + z 7) + 3.05 * E * B ≤ n * (u 0 + u 7) := by
    linarith only [hgap,(q.range (hS.nonneg u hu)).1,(q.range nz).2,ez,nz 0,nz 7,
      mul_le_mul_of_nonneg_left hlarge hE.le,hE,mul_nonneg q.ht (mul_pos hE hB).le]
  apply le_of_mul_le_mul_left _ hn₀
  linarith only [hi,mul_le_mul_of_nonneg_left (hstock hsign) hn₀.le,
    mul_le_mul_of_nonneg_left hu₇ hn₀.le,hH,mul_le_mul_of_nonneg_left hh hn₀.le,
    mul_pos hn₀ ha]

/-- At large excursions the entire residual correction to free output
fits within one sensor total, irrespective of the removal occupancy. -/
theorem BalanceRow.residual_range (q : BalanceRow k m E y n γ θ j l w β s δ)
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    {v : State} (hv : ∀ i, 0 ≤ v i)
    (he : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = E) :
    v 6 ≤ residual θ j l b v ∧ residual θ j l b v ≤ v 6 + E := by
  unfold residual
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hb₁ (hv 7),
      mul_nonneg (sub_nonneg.mpr q.t1) (add_nonneg (hv 3) (hv 5)),
      mul_nonneg (mul_nonneg q.ht q.hj) (hv 5),mul_nonneg q.hl (hv 2)]
  linarith only [he,hv 0,hv 1,mul_nonneg hb.le (hv 7),mul_nonneg q.ht (hv 3),
    mul_le_mul_of_nonneg_right q.j1 (mul_nonneg q.ht (hv 5)),
    mul_le_mul_of_nonneg_right (q.lg.trans q.g1) (hv 2)]

/-- On the positive side use the free sensor floor, and on the
negative side use the sign of the free sensor displacement. -/
theorem BalanceRow.tilted_output {σ : ℝ} (q : BalanceRow k m E y n γ θ j l w β σ δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hr₀ : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (hh₀ : y 7 ≤ 0.0625 * y 0)
    (hT : M 2 ≤ 3 * (E * B)) (hcap : B ≤ 1.2)
    (hB : 0 < B) (hv : y 4 * B = M 4 + M 5)
    (hX : M 0 ≤ E * B) (hH : n * M 6 ≤ 0.293 * n * y 0 * B + 3.05 * E * B)
    (h₆ : M 6 ≤ 0.37 * (E * B))
    (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    (hsmall : M 6 ≤ 1.612 * y 0 * B)
    (hnegcost : (∀ v ∈ S, v 6 ≤ 0.66 * R) →
      M 6 ≤ 1.134 * y 0 * B ∧ M 6 ≤ (0.175 * E + 0.202 * y 0) * B) : False := by
  obtain ⟨b,hb,hb₁,hf₀,hrow⟩ := q.removal_row hk hm hy
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨z₀,hz₀,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (fun v => |residual θ j l b v - residual θ j l b y|) by
      unfold residual; fun_prop).continuousOn
  obtain ⟨u,hu,hu₀,hs⟩ := test_linear hS hz₀ y (residual θ j l b)
      (by unfold residual; fun_prop) (by
    intro g v h
    have h' := hasDerivAt_pi.mp h
    exact (((((h' 6).add (h' 7)).sub ((h' 7).const_mul b)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
        ((h' 2).const_mul l))
  have hu' : |residual θ j l b x - residual θ j l b y| ≤
      |residual θ j l b u - residual θ j l b y| := (hmax hx).trans hu₀
  have heq : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ha₀ : y 0 ≤ E := by linarith only [heq,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hE : 0 < E := (hy.1 0).trans_le ha₀
  have h₀ : M 0 ≤ E * B := by
    linarith only [hX,mul_le_mul_of_nonneg_right ha₀ hB.le,mul_pos (hy.1 0) hB]
  have corr (v) (hv : v ∈ S) :
      |residual θ j l b v - residual θ j l b y - obs y 4 v| ≤ (3.12 - 2 * θ) * (E * B) := by
    have aux {a : ℝ} (ha : 0 ≤ a) (i : Filters.Index) :
        -(a * M i) ≤ a * obs y i v ∧ a * obs y i v ≤ a * M i := by
      rw [← abs_le,abs_mul,abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ((h i).bound v hv) ha
    have h₂ := aux (sub_nonneg.mpr q.t1) 3
    have h₃ := aux (mul_nonneg q.ht q.hj) 5
    have h₅ := aux q.hl 2
    have h₇ := aux hb.le 6
    norm_num [obs,Filters.read,residual] at h₂ h₃ h₅ h₇ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₅.1,h₅.2,h₇.1,h₇.2,
      q.atp_quarter hk hm hy hS h h₀ hY,mul_le_mul_of_nonneg_right hb₁ (h 6).pos,h₆,
      mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left hj q.ht,mul_nonneg q.ht (mul_pos hE hB).le]
  let W := residual θ j l b
  obtain ⟨s,hs₀,hs₁⟩ : ∃ s : ℝ, |s| = 1 ∧ s * (W u - W y) = |W u - W y| := by
    rcases le_total 0 (W u - W y) with h'|h'
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h']⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h']⟩
  have hW : (y 4 - (6.12 - 2 * θ) * E) * B ≤ s * (W u - W y) := by
    have ax := abs_sub (W x - W y) (W x - W y - obs y 4 x)
    rw [sub_sub_cancel,hx'] at ax
    unfold W at *
    linarith only [ax,hu',hv,hC,corr x hx,hs₁]
  have hi : (y 4 - 9.24 * E) * B ≤ s * obs y 4 u := by
    have ax := le_abs_self (s * (W u - W y - obs y 4 u))
    rw [abs_mul,hs₀,one_mul] at ax
    unfold W at *
    linarith only [ax,corr u hu,hW,mul_nonneg q.ht (mul_pos hE hB).le]
  obtain ⟨hstock,hl⟩ := q.tilted_stock hk hm hE hy hS h hr₀ hT hp ho hh₀
    hB hX hY hj (by rw [← hv,mul_div_assoc,mul_div_cancel_left₀ _ (hy.1 4).ne'])
    hH h₆ hsmall hb hb₁ hu hs₀ hW
  let c := 0.76 * y 0 / E
  have hc : c ≤ 1 := (div_le_one hE).mpr (by linarith only [ha₀,hE])
  have hc' : c * E = 0.76 * y 0 := div_mul_cancel₀ _ hE.ne'
  have hG : -(s * obs y 0 u) ≤ c * outside y * B := by
    apply le_of_mul_le_mul_left _ hE
    linarith only [hstock,congrArg (fun t => t * outside y * B) hc']
  have ha : -(s * obs y 0 u) + c * (y 0 + y 7) * B ≤ 0.76 * y 0 * B := by
    apply le_of_mul_le_mul_left _ hE
    unfold outside at hstock
    linarith only [hstock,congrArg (fun t => t * (y 0 + y 7) * B) hc',
      congrArg (fun t => t * y 0 * B) heq]
  have low (i : Filters.Index) : -(M i) ≤ s * obs y i u := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs₀,one_mul]
    exact (h i).bound u hu
  have ht : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have ht' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hr₁ : 0.70 * R - E ≤ y 4 := by
    linarith only [hp,ht',heq,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have hlow : 14.26 * E * B ≤ s * obs y 4 u := by
    linarith only [hi,mul_le_mul_of_nonneg_right hr₁ hB.le,
      mul_le_mul_of_nonneg_right hr₀ hB.le,mul_pos hE hB]
  have hr : s * (u 4 - y 4) ≤ 0 := by
    have he : u 4 - y 4 = -(obs y 4 u + obs y 5 u) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [he]
    linarith only [hlow,low 5,hC,mul_pos hE hB]
  have hf : c * (productPool y + (y 3 + y 5)) * B <
      s * (obs y 3 u + obs y 4 u) := by
    have hv' := mul_le_mul_of_nonneg_right hc (mul_pos (add_pos (add_pos (hy.1 6) (hy.1 7))
      (add_pos (hy.1 3) (hy.1 5))) hB).le
    unfold productPool
    have he' : y 3 + y 5 ≤ E := by linarith only [heq,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
    linarith only [hv',hi,hY,low 3,mul_le_mul_of_nonneg_right hr₁ hB.le,
      mul_le_mul_of_nonneg_right hr₀ hB.le,mul_le_mul_of_nonneg_right hp hB.le,
      mul_le_mul_of_nonneg_right he' hB.le,mul_pos hE hB]
  have hh : s * obs y 6 u ≤ M 6 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs₀,one_mul]
    exact (h 6).bound u hu
  have hy₀ : 1.32 * y 6 * B ≤ s * (u 6 - y 6) := by
    norm_num [obs,Filters.read] at hi hh
    linarith only [hi,hh,h₆,mul_le_mul_of_nonneg_right hr₁ hB.le,
      mul_le_mul_of_nonneg_right hr₀ hB.le,mul_le_mul_of_nonneg_right hp hB.le,
      mul_pos (hy.1 7) hB,mul_pos hE hB]
  have hyx : c * (y 0 + y 7) * y 6 * B ≤
      s * (u 0 * (u 6 - y 6) + y 6 * obs y 0 u) := by
    have aux (htop : 0.62 * y 0 ≤ u 0) : c * (y 0 + y 7) * y 6 * B ≤
        s * (u 0 * (u 6 - y 6) + y 6 * obs y 0 u) := by
      linarith only [mul_le_mul_of_nonneg_left hy₀ (hS.nonneg u hu 0),
        mul_le_mul_of_nonneg_left ha (hy.1 6).le,
        mul_le_mul_of_nonneg_right htop (mul_pos (hy.1 6) hB).le,
        mul_pos (mul_pos (hy.1 0) (hy.1 6)) hB]
    rcases le_total (0.62 * y 0) (u 0) with htop | htop
    · exact aux htop
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs₀ with hpos|hneg
    · rcases hl hpos with htop'|htop'
      case inr => exact aux htop'
      rcases le_total B 0.36 with hb'|hb'
      · exact aux (by linarith only [htop',mul_le_mul_of_nonneg_right hb' (hy.1 0).le,hy.1 0])
      have hwide : 10.5 * (u 6 - y 6) ≥ (23.13 * B - 3) * y 6 := by
        have hw (v) (hv : v ∈ S) : v 6 ≤ W v ∧ W v ≤ v 6 + E :=
          q.residual_range hb hb₁ (hS.nonneg v hv) (congrFun (hS.totals v hv) 0)
        have wy : y 6 ≤ W y ∧ W y ≤ y 6 + E :=
          q.residual_range hb hb₁ (fun i => (hy.1 i).le) heq
        have h₅ : M 5 ≤ E := by
          obtain ⟨z,hz,he⟩ := (h 5).attained
          have ez : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
          have nz := hS.nonneg z hz
          rw [← he]
          norm_num [obs,Filters.read]
          rw [abs_le]
          constructor <;> linarith only [ez,heq,nz 0,nz 1,nz 2,nz 3,nz 5,nz 7,
            hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
        have h₇ := abs_le.mp ((h 6).bound x hx)
        have hwx : M 4 ≤ |W x - W y| + E + M 6 := by
          rw [← hx',abs_le]
          norm_num [obs,Filters.read] at h₇ ⊢
          constructor <;> linarith only [h₇.1,h₇.2,wy.1,wy.2,(hw x hx).1,(hw x hx).2,
            le_abs_self (W x - W y),neg_le_abs (W x - W y)]
        rw [hpos,one_mul] at hs₁
        change |W x - W y| ≤ |W u - W y| at hu'
        linarith only [hwx,h₅,h₆,hv,hu',hs₁,wy.1,(hw u hu).2,
          mul_le_mul_of_nonneg_right hr₁ hB.le,
          mul_le_mul_of_nonneg_right hr₀ (show 0 ≤ 1.37 * B + 3 by positivity),
          mul_le_mul_of_nonneg_left (show y 6 ≤ 0.30 * R by linarith only [hp,hy.1 7])
            (show 0 ≤ 23.13 * B - 3 by linarith only [hb'])]
      have hquad : 0.76 * 10.5 * B ≤ (0.7675 - 0.293 * B) * (23.13 * B - 3) := by
        linarith only [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hcap),hb']
      rw [hpos,one_mul] at ha ⊢
      linarith only [mul_le_mul_of_nonneg_left hwide (hS.nonneg u hu 0),
        mul_le_mul_of_nonneg_left ha (hy.1 6).le,
        mul_le_mul_of_nonneg_right htop' (mul_nonneg
          (show 0 ≤ 23.13 * B - 3 by linarith only [hb']) (hy.1 6).le),
        mul_le_mul_of_nonneg_right hquad (mul_pos (hy.1 0) (hy.1 6)).le]
    have hcost : M 6 + c * (y 0 + y 7) * B ≤ 1.32 * y 0 * B := by
      have hwide (v) (hv : v ∈ S) : v 6 ≤ 0.66 * R := by
        have h₁ : |W v - W y| ≤ |W u - W y| := (hmax hv).trans hu₀
        have hw (x) (hx : x ∈ S) : x 6 ≤ W x :=
          (q.residual_range hb hb₁ (hS.nonneg x hx) (congrFun (hS.totals x hx) 0)).1
        have wy : W y ≤ y 6 + E :=
          (q.residual_range hb hb₁ (fun i => (hy.1 i).le) heq).2
        rw [hneg] at hs₁
        linarith only [h₁,le_abs_self (W v-W y),hw v hv,hw u hu,hS.nonneg u hu 6,
          wy,hs₁,hr₀,hp,hy.1 7,hE]
      obtain ⟨hsmall,hcost⟩ := hnegcost hwide
      rcases le_total c 0.17 with hc₀|hc₀
      · linarith only [hsmall,mul_le_mul_of_nonneg_right hc₀
          (mul_pos (add_pos (hy.1 0) (hy.1 7)) hB).le,
          mul_le_mul_of_nonneg_right hh₀ hB.le,mul_pos (hy.1 0) hB]
      have cc : 0 ≤ c := by unfold c; have := hy.1 0; positivity
      have hi : 0.175 * E + 0.202 * y 0 + c * (y 0 + y 7) ≤ 1.32 * y 0 := by
        linarith only [hc',mul_nonneg (sub_nonneg.mpr hc₀) (sub_nonneg.mpr ha₀),
          mul_le_mul_of_nonneg_left hh₀ cc,hy.1 0,hE]
      linarith only [hcost,mul_le_mul_of_nonneg_right hi hB.le]
    rw [hneg] at hy₀ ⊢
    have hu₇' := (le_abs_self _).trans ((h 6).bound u hu)
    norm_num [obs,Filters.read] at hu₇' ⊢
    linarith only [mul_le_mul_of_nonneg_left hy₀ (hy.1 0).le,
      mul_le_mul_of_nonneg_right (show u 0 ≤ y 0 by linarith only [htop,hy.1 0])
        (hS.nonneg u hu 6),mul_le_mul_of_nonneg_right hcost (hy.1 6).le,
      mul_le_mul_of_nonneg_right hu₇' (hy.1 6).le]
  have h₁ : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  rw [hrow u h₁] at hs
  have hθ := mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (hS.nonneg u hu 3)
  linarith only [congrArg (fun t => s * t) hs,congrArg (fun t => c * t * B) hf₀,
    mul_lt_mul_of_pos_left hf hm,mul_le_mul_of_nonneg_left hyx (mul_pos hb (hk 8)).le,
    mul_le_mul_of_nonneg_left hr hθ,mul_le_mul_of_nonneg_left hG q.hw.le]

/-- The removal gain is at most 0.265 at 6.25 percent occupancy. -/
theorem capped_removal (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    {b : ℝ} (hb : 0 < b)
    (hd : 0 ≤ D) (ht : b * (M 0 - M 6) ≤ D) (hv : b * y 0 * M 4 ≤ R * B) (hB : 0 ≤ B)
    {d : ℝ} (hd₀ : 0 ≤ d) (hcap : ∀ x ∈ S, x 6 ≤ d * R) :
    b * M 6 ≤ 0.265 * (d * D + B) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hE : 0 < E := by linarith only [he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hR : 0 < R := by linarith only [hE,hr]
  let Q := k 9 + k 10 + m
  have hQ : 0 < Q := add_pos (add_pos (hk 9) (hk 10)) hm
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  have hkR : k 8 * R ≤ 0.265 * Q := by
    have hy₆ : 0.236 * R ≤ y 6 := by
      linarith only [hr,hp,hh,he,hE,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_right _ (hy.1 0)
    have hi := mul_le_mul_of_nonneg_left hh hQ.le
    unfold Q at hi ⊢
    linarith only [hi,h₇,mul_le_mul_of_nonneg_left hy₆ (mul_pos (hk 8) (hy.1 0)).le,
      mul_pos (mul_pos (hk 8) hR) (hy.1 0)]
  obtain ⟨x,hx,u,hb₀,hu,heq⟩ := oriented hm hy hS h 6
  norm_num [rhs,hu] at heq
  have hxR := hcap x hx
  have hu' : b * (u 0 - M 6) ≤ D := by
    linarith only [ht,mul_le_mul_of_nonneg_left (hb₀ 0).2 hb.le]
  have hov : b * y 0 * u 4 ≤ R * B := by
    linarith only [hv,mul_le_mul_of_nonneg_left (hb₀ 4).2 (mul_pos hb (hy.1 0)).le]
  apply le_of_mul_le_mul_left _ hQ
  have hi := mul_le_mul_of_nonneg_right hkR (add_nonneg (mul_nonneg hd₀ hd) hB)
  unfold Q at hi ⊢
  linarith only [hi,congrArg (fun t => b * t) heq,
    mul_le_mul_of_nonneg_left hu' (mul_nonneg (hk 8).le (hS.nonneg x hx 6)),
    mul_le_mul_of_nonneg_left hxR (mul_nonneg (hk 8).le hd),
    mul_le_mul_of_nonneg_left hov (hk 8).le,mul_nonneg
      (mul_pos (mul_pos hb (hk 8)) (hy.1 0)).le (h 6).pos]



/-- The removal gain is at most 0.265 at 6.25 percent occupancy. -/
theorem double_removal (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    {b : ℝ} (hb : 0 < b)
    (hd : 0 ≤ D) (ht : b * (M 0 - M 6) ≤ D) (hv : b * y 0 * M 4 ≤ R * B) (hB : 0 ≤ B) :
    b * M 6 ≤ 0.265 * (D + B) := by
  apply le_trans (capped_removal hk hm hy hS h hr hp hh hb hd ht hv hB
    (show (0:ℝ) ≤ 1 by norm_num) ?_) (by rw [one_mul])
  intro x hx
  have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  linarith only [ht',hS.nonneg x hx 4,hS.nonneg x hx 5,hS.nonneg x hx 7]

/-- The abundance and stimulated output band require just one additional
occupancy test, independent of the nucleotide and transfer rates. -/
theorem sixteenth_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hocc : y 7 ≤ 0.0625 * y 0) :
    Global k m E R := by
  have hh := hocc
  rcases le_total (k 10) (15 * m) with ho|ho
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inr ho)
  rcases le_total (k 3 + k 4) (k 0) with ha|ha
  · apply throughput_global hk hm hE hy hr hp hp' hh
    have hf : cycleRate k m ≤ k 4 := by
      apply (div_le_iff₀ (add_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) hm)).mpr
      linarith only [mul_pos (hk 4) (hk 3),mul_pos (hk 4) (hk 4),mul_pos (hk 4) hm]
    linarith only [hf,ha,hm,hk 3,hk 4]
  rcases le_total (Sensor.ratio k) 2 with hα|hα
  · exact Copy.Center.Facet.catalytic hk hm hE hy hr (by linarith only [hr,hp]) hp'
      (by linarith only [hh,hy.1 0]) (Or.inl hα)
  rcases le_total (donorExit k m (y 4)) (k 0) with hg|hg
  · exact return_global hk hm hE hy hr hp hp' hh hg
  rcases le_total (5 * loadRatio k m * E) R with hn|hn
  · exact competition_global hk hm hE hy hr hp hp' hh hn
  have hn : 7 ≤ loadRatio k m := by
    apply le_of_mul_le_mul_right _ hE
    linarith only [hn,hr]
  obtain ⟨γ,θ,j,l,w,β,s,δ,q⟩ := balanced_exists hk hm hy
  have hR : 0 < R := by linarith only [hr,hE]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  apply global_of_attractor hk hm hE hR y hy
  intro S hS _ v hv
  obtain ⟨M,h⟩ := peaks_exist hS ⟨v,hv⟩ y
  obtain ⟨U,hu⟩ := peaks hS ⟨v,hv⟩ y
  let B := (U 4 + U 5) / y 4
  have hB : 0 ≤ B := div_nonneg (add_nonneg (hu 4).pos (hu 5).pos) (hy.1 4).le
  have hv' : y 4 * B = U 4 + U 5 := mul_div_cancel₀ _ (hy.1 4).ne'
  let D := max (U 0) (E * (U 4 + U 5) / y 4)
  have hX : U 0 ≤ D := le_max_left _ _
  have hW : E * (U 4 + U 5) / y 4 ≤ D := le_max_right _ _
  have h₃ (x) (hx : x ∈ S) : x 3 ≤ E := by
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
    have h₀ := hS.nonneg x hx
    linarith only [he,h₀ 0,h₀ 1,h₀ 2,h₀ 5,h₀ 7]
  have hv₀ (x) (hx : x ∈ S) : |x 4 - y 4| ≤ U 4 + U 5 := by
    have ht' : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have he : x 4 - y 4 = -(obs y 4 x + obs y 5 x) := by
      norm_num [obs,Filters.read]
      linarith only [ht,ht']
    rw [he,abs_neg]
    exact (abs_add_le _ _).trans (add_le_add ((hu 4).bound x hx) ((hu 5).bound x hx))
  obtain ⟨hY,hC,hT⟩ := energy_stock hk hm hy hS hu h₃ hv₀ hX hW
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hstock : U 0 ≤ E * (U 4 + U 5) / y 4 := by
    by_contra! hstock
    have hD : 0 < D := lt_of_lt_of_le
      (show 0 < U 0 by
        have hi := mul_nonneg hE.le hB
        rw [mul_div_assoc] at hstock
        exact hi.trans_lt hstock) hX
    have hV : E * U 4 ≤ y 4 * D := by
      linarith only [(div_le_iff₀ (hy.1 4)).mp hW,mul_nonneg hE.le (hu 5).pos]
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    have hH : U 6 ≤ 0.4 * D := by
      by_contra! hh'
      have hv' : 1 * y 0 * U 4 ≤ R * (0.76 * D) := by
        have he' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
        linarith only [hV,mul_le_mul_of_nonneg_right he' (hu 4).pos,
          mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by linarith only [ht,hp,hy.1 5]) hD.le]
      have hi := turnover_removal hk hm hy hS hu hr hp hh zero_lt_one
        (by positivity : 0 ≤ 0.6 * D) (by linarith only [hX,hh']) hv' (by positivity)
      linarith only [hi,hh',hD]
    have h₀ : D ≤ loadRatio k m * (D - U 6) := by
      linarith only [mul_le_mul_of_nonneg_right hn
        (show 0 ≤ D - U 6 by linarith only [hH,hD]),hH,hD]
    have he' (x) (hx : x ∈ S) : x 3 * |x 4 - y 4| ≤ y 4 * D := by
      linarith only [mul_le_mul (h₃ x hx) (hv₀ x hx) (abs_nonneg _) hE.le,
        (div_le_iff₀ (hy.1 4)).mp hW]
    have hx : U 0 < D := by
      by_contra! h'
      have hi := le_antisymm hX h'
      rw [← hi] at h₀ he' hY hD
      exact (q.fast_stock hk hm hy hS hu ha hg he' hY hD).not_ge h₀
    exact hx.not_ge (max_le le_rfl hstock.le)
  have hd : D = E * B := by
    unfold D B
    rw [max_eq_right hstock,mul_div_assoc]
  rw [hd] at hX hY hC hT hW
  have hj := q.donor_quarter hk hm hy hS hu h₃ hv₀ hW hY
  have hn₀ := q.hn₀
  have h₀ := hy.1 0
  have ha' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hvn : y 0 * U 4 ≤ R * (0.76 * y 0 * B) := by
    linarith only [congrArg (fun t => y 0*t) hv',mul_nonneg h₀.le (hu 5).pos,
      mul_le_mul_of_nonneg_right (show y 4 ≤ 0.76 * R by linarith only [hp,ht,hy.1 5])
        (mul_nonneg h₀.le hB)]
  have h₆ : U 6 ≤ 0.37 * (E * B) := by
    by_contra! hbad
    have hi := double_removal hk hm hy hS hu hr hp hocc zero_lt_one
      (show 0 ≤ 0.63 * E * B by positivity) (by linarith only [hX,hbad])
      (show 1 * y 0 * U 4 ≤ R * (0.76 * y 0 * B) by linarith only [hvn]) (by positivity)
    linarith only [hi,hbad,mul_le_mul_of_nonneg_right ha' hB,mul_nonneg hE.le hB]
  have hgap : loadRatio k m * (U 0 - U 6) ≤
      (0.343 * loadRatio k m * y 0 + 11.5 * E) * B := by
    have hi := q.contrast_stock_gap hk hm hE hy hS hu hr hp' ho hh hX hY h₆ hj hW hT
    apply le_of_mul_le_mul_left _ hE
    linarith only [hi]
  have hrem : loadRatio k m * U 6 ≤ 0.293 * loadRatio k m * y 0 * B + 3.05 * E * B := by
    have hi := double_removal hk hm hy hS hu hr hp hocc hn₀ (by positivity) hgap
      (show loadRatio k m * y 0 * U 4 ≤ R * (0.76 * loadRatio k m * y 0 * B) by
        linarith only [mul_le_mul_of_nonneg_left hvn hn₀.le]) (by positivity)
    linarith only [hi,mul_nonneg hE.le hB,mul_nonneg (mul_pos hn₀ h₀).le hB]
  have hlocal : U 0 - U 6 ≤ 5.32 * y 0 * B := by
    rcases le_total E (5.32 * y 0) with hsmall|hlarge
    · linarith only [hX,mul_le_mul_of_nonneg_right hsmall hB,(hu 6).pos]
    have hG : 0.8 * E ≤ y 1 + y 2 + y 3 + y 5 := by
      linarith only [he,hlarge,hocc,hy.1 0]
    have hw : 4 * w * E ≤ 5.32 * loadRatio k m * (k 0 + m) * y 0 := by
      linarith only [mul_le_mul_of_nonneg_left hG q.hw.le,q.flux,(load_eq hk hm hy).2.2.1,
        mul_le_mul_of_nonneg_left hocc (mul_pos hn₀ hm).le,
        mul_pos (mul_pos hn₀ (hk 0)) (hy.1 0),mul_pos (mul_pos hn₀ hm) (hy.1 0)]
    apply le_of_mul_le_mul_left _ (mul_pos hn₀ (add_pos (hk 0) hm))
    linarith only [q.series_stock hk hm hy hS hu ha h₃ hv₀ hW hX hY,
      mul_le_mul_of_nonneg_right hw hB]
  have hsmall : U 6 ≤ 1.612 * y 0 * B := by
    have hi := double_removal hk hm hy hS hu hr hp hocc zero_lt_one
      (show 0 ≤ 5.32 * y 0 * B by positivity) (by linarith only [hlocal])
      (show 1 * y 0 * U 4 ≤ R * (0.76 * y 0 * B) by linarith only [hvn]) (by positivity)
    linarith only [hi,mul_nonneg h₀.le hB]
  have hnegcost (hc : ∀ x ∈ S, x 6 ≤ 0.66 * R) :
      U 6 ≤ 1.134 * y 0 * B ∧ U 6 ≤ (0.175 * E + 0.202 * y 0) * B := by
    have aux (d : ℝ) (hd : 0 ≤ d) (ht : U 0 - U 6 ≤ d) :=
      capped_removal hk hm hy hS hu hr hp hocc zero_lt_one hd
        (by linarith only [ht])
        (show 1 * y 0 * U 4 ≤ R * (0.76 * y 0 * B) by linarith only [hvn])
        (by positivity) (by norm_num : (0:ℝ) ≤ 0.66) hc
    constructor
    · linarith only [aux _ (by positivity) hlocal,mul_nonneg h₀.le hB]
    linarith only [aux (E * B) (by positivity) (by linarith only [hX,(hu 6).pos]),
      mul_nonneg h₀.le hB,mul_nonneg hE.le hB]
  have hcap : B ≤ 1.2 := by
    obtain ⟨x,hx,hx'⟩ := (hu 4).attained
    obtain ⟨z,hz,hz'⟩ := (hu 5).attained
    have tx : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
    have tz : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
    have nx := hS.nonneg x hx
    have nz := hS.nonneg z hz
    have h₄ : U 4 ≤ 0.76 * R := by
      rw [← hx']
      norm_num [obs,Filters.read]
      rw [abs_le]
      constructor <;> linarith only [hp,hp',hr,hE,tx,nx 4,nx 5,nx 6,nx 7]
    have h₅ : U 5 ≤ E := by
      rw [← hz']
      norm_num [obs,Filters.read]
      rw [abs_le]
      constructor <;> linarith only [tz,he,nz 0,nz 1,nz 2,nz 3,nz 5,nz 7,
        hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
    apply le_of_mul_le_mul_left _ (hy.1 4)
    linarith only [h₄,h₅,hv',ht,hp',he,hr,hE,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have hzero : U 6 = 0 := by
    rcases hB.eq_or_lt with he|he
    · rw [← he,mul_zero,mul_zero] at h₆
      exact le_antisymm h₆ (hu 6).pos
    exact (q.tilted_output hk hm hy hS hu hr hp' ho (by linarith only [hocc,hy.1 0])
      hT hcap he hv' hX hrem h₆ hY hC hj hsmall hnegcost).elim
  have hz : M 5 = 0 := by
    obtain ⟨x,hx,he⟩ := (h 5).attained
    exact le_antisymm (he.ge.trans (((hu 6).bound x hx).trans_eq hzero)) (h 5).pos
  obtain ⟨h₀,hz',ht',hv',hd⟩ := comparison hk hm hy hS h (recycle_bounds hk hm hy)
  rw [hz,mul_zero] at h₀ hz' ht' hv' hd
  apply recover hk hm hy hS hv
  intro i
  apply abs_nonpos_iff.mp
  apply ((h i).bound v hv).trans
  fin_cases i <;> norm_num <;> first | assumption | exact hz.le


/-- A rate test using only the top of the equilibrium output interval. -/
theorem sixteenth_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : 4.8 * k 8 * R ≤ k 9 + k 10 + m) :
    Global k m E R := by
  apply sixteenth_global hk hm hE hy hr hp hp'
  have h₇ := hy.2 7
  norm_num [envz_field] at h₇
  apply le_of_mul_le_mul_left _ (add_pos (add_pos (hk 9) (hk 10)) hm)
  linarith only [h₇,mul_le_mul_of_nonneg_right hc (hy.1 0).le,
    mul_le_mul_of_nonneg_left hp' (mul_pos (hk 8) (hy.1 0)).le,
    mul_pos (mul_pos (hk 8) (hy.1 0)) (hy.1 7)]

/-- The earlier four percent global result. -/
theorem four_percent_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hocc : y 7 ≤ 0.04 * y 0) :
    Global k m E R := by
  apply sixteenth_global hk hm hE hy hr hp hp'
  linarith only [hocc,hy.1 0]

/-- The earlier four percent test result. -/
theorem four_percent_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : 7.5 * k 8 * R ≤ k 9 + k 10 + m) :
    Global k m E R := by
  apply sixteenth_test hk hm hE hy hr hp hp'
  linarith only [hc,mul_pos (hk 8) (by linarith only [hr,hE] : 0 < R)]

/-- The earlier 2.5 percent global result. -/
theorem fortieth_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hocc : y 7 ≤ 0.025 * y 0) :
    Global k m E R := by
  apply four_percent_global hk hm hE hy hr hp hp'
  linarith only [hocc,hy.1 0]

/-- The earlier 2.5 percent test result. -/
theorem fortieth_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : 12 * k 8 * R ≤ k 9 + k 10 + m) :
    Global k m E R := by
  apply four_percent_test hk hm hE hy hr hp hp'
  linarith only [hc,mul_pos (hk 8) (by linarith only [hr,hE] : 0 < R)]

/-- The earlier two percent global result. -/
theorem two_percent_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R) (hocc : y 7 ≤ 0.02 * y 0) :
    Global k m E R := by
  apply fortieth_global hk hm hE hy hr hp hp'
  linarith only [hocc,hy.1 0]

/-- The earlier two percent test result. -/
theorem two_percent_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y)
    (hr : 35 * E ≤ R) (hp : 0.24 * R ≤ y 6 + y 7)
    (hp' : y 6 + y 7 ≤ 0.30 * R)
    (hc : 15 * k 8 * R ≤ k 9 + k 10 + m) :
    Global k m E R := by
  apply fortieth_test hk hm hE hy hr hp hp'
  linarith only [hc,mul_pos (hk 8) (by linarith only [hr,hE] : 0 < R)]

/-- Intermediate competition at 1.6 percent occupancy. -/
theorem two_percent_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 0 = 0.5 ∧ y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧
      loadRatio k 1 = 20 ∧ k 10 * y 7 = 10.41 ∧
      0.01 * y 0 < y 7 ∧ 15 * k 8 * 35 ≤ k 9 + k 10 + 1 ∧
      90 < cycleRate k 1 ∧ 60 < donorExit k 1 (y 4) := by
  let y : State := ![0.5,0.092,0.1,0.1,25.35,0.2,9.442,0.008]
  let k : Fin 11 → ℝ := ![1,1.008/0.092,20.36/0.092,1,201.6,20.26/(0.1*25.35),1,
    19.86/0.2,10.426/(0.5*9.442),1,10.41/0.008]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply two_percent_test hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

/-- Intermediate competition at 2.2 percent occupancy. -/
theorem fortieth_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 0 = 0.5 ∧ y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧
      loadRatio k 1 = 20 ∧ k 10 * y 7 = 10.47 ∧
      0.02 * y 0 < y 7 ∧ 12 * k 8 * 35 ≤ k 9 + k 10 + 1 ∧
      k 9 + k 10 + 1 < 15 * k 8 * 35 ∧
      90 < cycleRate k 1 ∧ 60 < donorExit k 1 (y 4) := by
  let y : State := ![0.5,0.089,0.1,0.1,25.35,0.2,9.439,0.011]
  let k : Fin 11 → ℝ := ![1,1.011/0.089,20.42/0.089,1,202.2,20.32/(0.1*25.35),1,
    19.92/0.2,10.492/(0.5*9.439),1,10.47/0.011]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply fortieth_test hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

/-- Intermediate competition at 3.5 percent occupancy. -/
theorem four_percent_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 0 = 0.5 ∧ y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧
      loadRatio k 1 = 20 ∧ k 10 * y 7 = 10.6 ∧
      0.025 * y 0 < y 7 ∧ 7.5 * k 8 * 35 ≤ k 9 + k 10 + 1 ∧
      k 9 + k 10 + 1 < 12 * k 8 * 35 ∧
      90 < cycleRate k 1 ∧ 60 < donorExit k 1 (y 4) := by
  let y : State := ![0.5,0.0825,0.1,0.1,25.35,0.2,9.4325,0.0175]
  let k : Fin 11 → ℝ := ![1,1.0175/0.0825,20.55/0.0825,1,203.5,20.45/(0.1*25.35),1,
    20.05/0.2,10.635/(0.5*9.4325),1,10.6/0.0175]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply four_percent_test hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

/-- Intermediate competition at 5.4 percent occupancy. -/
theorem sixteenth_example :
    ∃ (k : Fin 11 → ℝ) (y : State), (∀ i, 0 < k i) ∧
      Growth.PositiveSteady k 1 1 35 y ∧ Global k 1 1 35 ∧
      y 0 = 0.5 ∧ y 6 + y 7 = 0.27 * 35 ∧ k 0 = 1 ∧
      loadRatio k 1 = 20 ∧ k 10 * y 7 = 10.79 ∧
      0.04 * y 0 < y 7 ∧ 4.8 * k 8 * 35 ≤ k 9 + k 10 + 1 ∧
      k 9 + k 10 + 1 < 7.5 * k 8 * 35 ∧
      90 < cycleRate k 1 ∧ 60 < donorExit k 1 (y 4) := by
  let y : State := ![0.5,0.073,0.1,0.1,25.35,0.2,9.423,0.027]
  let k : Fin 11 → ℝ := ![1,1.027/0.073,20.74/0.073,1,205.4,20.64/(0.1*25.35),1,
    20.24/0.2,10.844/(0.5*9.423),1,10.79/0.027]
  have hk : ∀ i, 0 < k i := by intro i; fin_cases i <;> norm_num [k]
  have hy : Growth.PositiveSteady k 1 1 35 y := by
    constructor
    · intro i; fin_cases i <;> norm_num [y]
    unfold Growth.Steady
    rw [envz_field]
    intro i
    fin_cases i <;> norm_num [k,y]
  refine ⟨k,y,hk,hy,?_,?_⟩
  · apply sixteenth_test hk zero_lt_one zero_lt_one hy
    all_goals norm_num [k,y]
  norm_num [k,y,loadRatio,cycleRate,donorExit]

end LeanTheory.CRN.Design.Critical.Driven
