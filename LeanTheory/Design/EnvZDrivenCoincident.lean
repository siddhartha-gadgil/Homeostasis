/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenPartition

/-! # Comparing the signed sensor and residual peaks -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}

/-- A maximizer with an absolute lower bound on ADP stock. -/
theorem BalanceRow.signed_top (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) {x : State} (hx : x ∈ S) :
    ∃ u ∈ S, (∀ v ∈ S, mixed n γ θ j l v ≤ mixed n γ θ j l u) ∧
      0.83 * y 0 ≤ u 0 + u 7 := by
  have hn₀ := q.hn₀
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩
    (show Continuous (mixed n γ θ j l) by unfold mixed; fun_prop).continuousOn
  obtain ⟨u,hu,hu',hs⟩ := mixed_peak hS hz n γ θ j l
  have nu := hS.nonneg u hu
  have eu : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have ey : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun (equilibrium_totals hm y hy.2) 0
  have hfloor := q.mixed_floor hk hm hE hy hS hr hp ho hu (fun _ hv => (hmax hv).trans hu')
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
  have hstock : 0.83 * y 0 ≤ u 0 + u 7 := by
    rcases le_total D A with hd | hd
    · apply le_of_mul_le_mul_left _ (mul_pos hn₀ (add_pos (hk 0) hm))
      linarith only [hc,hb,mul_le_mul_of_nonneg_left hd q.hw.le]
    unfold D A at hd
    linarith only [hd,ey,eu,hy.1 7,hy.1 0]
  exact ⟨u,hu,fun _ hv => (hmax hv).trans hu',hstock⟩

/-- A large signed residual forces the mixed row away from its
same-sign extreme. The gap pays for both sensor corrections. -/
theorem BalanceRow.reserve_gap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hB : 0 < B) (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B)) (hH : M 6 ≤ 0.08 * (E * B))
    {x : State} (hx : x ∈ S) {a : ℝ} (ha : |a| = 1)
    (hW : (y 4 - 5.83 * E) * B ≤ a * (residual θ j l β x - residual θ j l β y)) :
    ∃ z ∈ S, a * (mixed n γ θ j l x - mixed n γ θ j l z) ≤ -((11.5 + 2 * θ) * E * B) ∧
      (a = 1 → 0.83 * y 0 ≤ z 0 + z 7) := by
  let L := balancedRow n γ θ j l β s δ
  let D := E * B
  have hD : 0 ≤ D := mul_nonneg hE.le hB.le
  let Z := mixed n γ θ j l
  have hi : (1-θ)*M 3 + θ*j*M 5 + l*M 2 ≤ (2.75 - 2 * θ) * D := by
    unfold D
    linarith only [q.atp_quarter hk hm hy hS h hX hY,
      mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left hj q.ht,mul_nonneg q.ht (mul_nonneg hE.le hB.le)]
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have hr' : 23.16 * E + 0.16 * δ * E ≤ y 4 := by
    linarith only [q.weight_cap hk hm hE hy hr hp ho,he,ht,hp,hr,hE,
      hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have aux (v : ℝ) : a*v ≤ |v| := by
    simpa only [abs_mul,ha,one_mul] using le_abs_self (a*v)
  have h₆ : a * ((δ-β) * obs y 6 x) ≤ (δ+1) * M 6 := by
    apply (aux _).trans
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith only [q.hb,q.hd,q.b1])
      ((h 6).bound x hx) (abs_nonneg _) (add_nonneg q.hd zero_le_one)
  have hid : L x - L y = residual θ j l β x - residual θ j l β y +
      (1-s)*(Z x - Z y) - (δ-β)*obs y 6 x := by
    norm_num [L,balancedRow,Z,obs,Filters.read]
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
  have hv := q.stationary_bound hk hm hy hS h hv' hs' (D := 0.75 * D)
    (by unfold D at *; linarith only [hD,hY]) (by unfold D; linarith only [hC])
    (by unfold D at *; linarith only [hD,hH])
  have hc : |L v - L y - (1-s)*(Z v - Z y) - obs y 4 v| ≤
      (1-θ)*M 3 + θ*j*M 5 + l*M 2 + δ*M 6 := (q.split_cost h hv').2
  have hgap : (1-s) * (a * (Z x - Z v)) ≤ -((11.5 + 2 * θ) * E * B) := by
    have hv₁ : |obs y 4 v| ≤ 4 * (0.75 * D) := hv
    unfold D at *
    linarith only [hle,congrArg (fun t => a*t) hid,h₆,hW,hH,
      mul_le_mul_of_nonneg_left hH q.hd,mul_le_mul_of_nonneg_right hr' hB.le,
      aux (L v - L y - (1-s)*(Z v - Z y) - obs y 4 v),hc,hi,aux (obs y 4 v),hv₁]
  have hgap' : a * (Z x - Z v) ≤ -((11.5 + 2 * θ) * E * B) := by
    by_contra! hg
    have hpos := mul_pos (mul_pos (show 0 < 11.5 + 2 * θ by linarith only [q.ht]) hE) hB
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

/-- A large signed residual forces the mixed row away from its
same-sign extreme. The gap pays for both sensor corrections. -/
theorem BalanceRow.coincident_gap (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hB : 0 < B) (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B)) (hH : M 6 ≤ 0.064 * (E * B))
    {x : State} (hx : x ∈ S) {a : ℝ} (ha : |a| = 1)
    (hW : (y 4 - 5.814 * E) * B ≤ a * (residual θ j l β x - residual θ j l β y)) :
    ∃ z ∈ S, a * (mixed n γ θ j l x - mixed n γ θ j l z) ≤ -(11.5 * E * B) ∧
      (a = 1 → 0.83 * y 0 ≤ z 0 + z 7) := by
  obtain ⟨z,hz,hgap,hstock⟩ := q.reserve_gap hk hm hE hy hS h hr hp ho hB hX hY hC hj
    (by linarith only [hH,mul_pos hE hB]) hx ha (by linarith only [hW,mul_pos hE hB])
  exact ⟨z,hz,by linarith only [hgap,mul_nonneg q.ht (mul_pos hE hB).le],hstock⟩

/-- Directional stock control at the output peak, with no inverse
competition error. -/
theorem BalanceRow.reserve_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hT : M 2 ≤ 3 * (E * B))
    (hp' : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hh : y 7 ≤ 0.01 * y 0) (hn : 7 ≤ n)
    (hB : 0 < B) (hcap : B ≤ 1.2)
    (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    (hH : n * M 6 ≤ 0.064 * n * y 0 * B + 0.5 * E * B)
    (h₆ : M 6 ≤ 0.08 * (E * B))
    {u : State} (hu : u ∈ S) {a : ℝ} (hs : |a| = 1)
    (hW : (y 4 - 5.83 * E) * B ≤ a * (residual θ j l β u - residual θ j l β y)) :
    E * (-(a * obs y 0 u)) ≤ 0.9 * y 0 * outside y * B ∧
      E * (-(a * obs y 0 u) + M 6) ≤ 0.9 * y 0 * outside y * B + 0.064 * E * y 0 * B ∧
      (a = 1 → 0.73 * y 0 ≤ u 0) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have ha := hy.1 0
  have ha' : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  let G := outside y
  have hG : 0 < G := add_pos (add_pos (add_pos (hy.1 1) (hy.1 2)) (hy.1 3)) (hy.1 5)
  have hn₀ := q.hn₀
  have hP (v) (hv : v ∈ S) : v 3 ≤ 1.44 * G := by
    have hi := (q.cross_stock hk hm hE hy hS hr hp' ho hv).2 (by linarith only [hh,ha])
    apply le_of_mul_le_mul_left _ hn₀
    have hu : v 3 ≤ outside v := by
      unfold outside
      linarith only [hS.nonneg v hv 1,hS.nonneg v hv 2,hS.nonneg v hv 5]
    change n * outside v ≤ 1.254 * (1+n) * G at hi
    linarith only [hi,mul_le_mul_of_nonneg_right hn hG.le,hG,
      mul_le_mul_of_nonneg_left hu hn₀.le]
  let D := E * B
  have hD : 0 ≤ D := (mul_pos hE hB).le
  obtain ⟨z,hz,hgap,hstock⟩ := q.reserve_gap hk hm hE hy hS h hr hp' ho hB
    hX hY hC hj h₆ hu hs hW
  have h₆ : M 6 ≤ 0.4 * D := by linarith only [h₆,hD]
  have hi := q.signed_mixed hk hm hy hS h
    (show M 3 ≤ 3 * D by unfold D; linarith only [hY,mul_nonneg hE.le hB.le]) hC
    (by linarith only [h₆,hD]) hP hz
  dsimp only at hi
  have hb := q.signed_band hk hm hE hy hS h hr hp' ho hX hY hC h₆ hj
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
  have hmixed : L * E * (n * (-(a * obs y 0 u)) + 2 * E * B) ≤
      n * (E * n * k 0 * M 6 + 0.55 * w * 1.44 * G * D) := by
    apply le_of_mul_le_mul_left _ (hy.1 4)
    have hz : n * (-(a * obs y 0 u)) + 2 * E * B ≤ |mixed n γ θ j l z - mixed n γ θ j l y| - K := by
      unfold K at *
      linarith only [hK,hgap,haux,ha₁,mul_le_mul_of_nonneg_right q.t1 (mul_pos hE hB).le]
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
  have hw' : E * n * k 0 ≤ 1.02 * L * G := by
    have h₀ := q.stock (E := E) (R := R) y
    rw [show velocity k m E R y = 0 from funext hy.2,
      show mixed n γ θ j l 0 = 0 by simp [mixed]] at h₀
    have hi : y 7 ≤ 0.01 * E := by linarith only [hh,ha']
    unfold L G outside
    linarith only [h₀,congrArg (fun t => n*k 0*t) he,congrArg (fun t => n*m*t) he,
      mul_le_mul_of_nonneg_left hi (mul_pos hn₀ (hk 0)).le,mul_pos (mul_pos hn₀ hm) hE,
      mul_pos (mul_pos hn₀ (hk 0)) hE]
  have hge : G ≤ E := by unfold G outside; linarith only [he,ha,hy.1 7]
  have hZ : E * (n * (-(a * obs y 0 u)) + 0.5 * E * B) ≤ 0.9 * n * y 0 * G * B := by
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
  have hg : E * (-(a * obs y 0 u)) ≤ 0.9 * y 0 * G * B := by
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [hZ,mul_pos (mul_pos hE hE) hB]
  have hga : E * (-(a * obs y 0 u) + M 6) ≤ 0.9 * y 0 * G * B + 0.064 * E * y 0 * B := by
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [hZ,mul_le_mul_of_nonneg_left hH hE.le]
  refine ⟨hg,hga,?_⟩
  intro hsign
  rw [hsign,one_mul] at hga hgap
  have hu₇ := (le_abs_self _).trans ((h 6).bound u hu)
  norm_num [obs,Filters.read] at hu₇
  rcases le_total B 0.1 with hsmall|hlarge
  · have hi : -(obs y 0 u) + M 6 ≤ 0.097 * y 0 := by
      apply le_of_mul_le_mul_left _ hE
      linarith only [hga,mul_le_mul_of_nonneg_left hsmall (mul_pos ha hE).le,
        mul_le_mul_of_nonneg_right hge (mul_pos ha hB).le,mul_pos ha hE]
    norm_num [obs,Filters.read] at hi
    linarith only [hi,hu₇,ha]
  have ez : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun (hS.totals z hz) 0
  have nz := hS.nonneg z hz
  have hi : n * (z 0 + z 7) + 0.5 * E * B ≤ n * (u 0 + u 7) := by
    linarith only [hgap,(q.range (hS.nonneg u hu)).1,(q.range nz).2,ez,nz 0,nz 7,
      mul_le_mul_of_nonneg_left hlarge hE.le,hE,mul_nonneg q.ht (mul_pos hE hB).le]
  apply le_of_mul_le_mul_left _ hn₀
  linarith only [hi,mul_le_mul_of_nonneg_left (hstock hsign) hn₀.le,
    mul_le_mul_of_nonneg_left hu₇ hn₀.le,hH,mul_le_mul_of_nonneg_left hh hn₀.le,
    mul_le_mul_of_nonneg_left hcap (mul_pos hn₀ ha).le,mul_pos hn₀ ha]

/-- Directional stock control at the output peak, with no inverse
competition error. -/
theorem BalanceRow.coincident_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (h : ∀ i, Peak S (obs y i) (M i))
    (hr : 35 * E ≤ R) (hT : M 2 ≤ 3 * (E * B))
    (hp' : y 6 + y 7 ≤ 0.30 * R) (ho : 15 * m ≤ k 10)
    (hh : y 7 ≤ 0.01 * y 0) (hn : 7 ≤ n)
    (hB : 0 < B) (hcap : B ≤ 1.2)
    (hX : M 0 ≤ E * B) (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    (hH : M 6 ≤ 0.064 * y 0 * B)
    {u : State} (hu : u ∈ S) {a : ℝ} (hs : |a| = 1)
    (hW : (y 4 - 5.814 * E) * B ≤ a * (residual θ j l β u - residual θ j l β y)) :
    E * (-(a * obs y 0 u)) ≤ 0.9 * y 0 * outside y * B ∧
      (a = 1 → 0.73 * y 0 ≤ u 0) := by
  have ha : y 0 ≤ E := by
    have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
      congrFun (equilibrium_totals hm y hy.2) 0
    linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  obtain ⟨hg,_,hl⟩ := q.reserve_stock hk hm hE hy hS h hr hT hp' ho hh hn hB hcap hX hY hC hj
    (by linarith only [mul_le_mul_of_nonneg_left hH q.hn₀.le,mul_pos hE hB])
    (by linarith only [hH,mul_le_mul_of_nonneg_right ha hB.le,mul_pos hE hB])
    hu hs (by linarith only [hW,mul_pos hE hB])
  exact ⟨hg,hl⟩

/-- At a large residual peak the free output and removal flux both
move in the direction of the output displacement. -/
theorem BalanceRow.reserve_output {σ : ℝ} (q : BalanceRow k m E y n γ θ j l w β σ δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hr₀ : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (hh₀ : y 7 ≤ 0.01 * y 0) (hn : 7 ≤ n)
    (hT : M 2 ≤ 3 * (E * B)) (hcap : B ≤ 1.2)
    (hB : 0 < B) (hv : y 4 * B = M 4 + M 5)
    (hX : M 0 ≤ E * B) (hH : n * M 6 ≤ 0.064 * n * y 0 * B + 0.5 * E * B)
    (h₆ : M 6 ≤ 0.08 * (E * B))
    (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    : False := by
  obtain ⟨x,hx,hx'⟩ := (h 4).attained
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (residual θ j l β)
      (by unfold residual; fun_prop) (by
    intro g v h
    have h' := hasDerivAt_pi.mp h
    exact (((((h' 6).add (h' 7)).sub ((h' 7).const_mul β)).add
      (((h' 3).add (h' 5)).const_mul (1-θ))).add ((h' 5).const_mul (θ*j))).add
        ((h' 2).const_mul l))
  have heq : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ha₀ : y 0 ≤ E := by linarith only [heq,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hE : 0 < E := (hy.1 0).trans_le ha₀
  have h₀ : M 0 ≤ E * B := by
    linarith only [hX,mul_le_mul_of_nonneg_right ha₀ hB.le,mul_pos (hy.1 0) hB]
  have corr (v) (hv : v ∈ S) :
      |residual θ j l β v - residual θ j l β y - obs y 4 v| ≤ 2.83 * (E * B) := by
    have aux {a : ℝ} (ha : 0 ≤ a) (i : Filters.Index) :
        -(a * M i) ≤ a * obs y i v ∧ a * obs y i v ≤ a * M i := by
      rw [← abs_le,abs_mul,abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ((h i).bound v hv) ha
    have h₂ := aux (sub_nonneg.mpr q.t1) 3
    have h₃ := aux (mul_nonneg q.ht q.hj) 5
    have h₅ := aux q.hl 2
    have h₇ := aux q.hb.le 6
    norm_num [obs,Filters.read,residual] at h₂ h₃ h₅ h₇ ⊢
    rw [abs_le]
    constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₅.1,h₅.2,h₇.1,h₇.2,
      q.atp_quarter hk hm hy hS h h₀ hY,mul_le_mul_of_nonneg_right q.b1 (h 6).pos,h₆,
      mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr q.t1),
      mul_le_mul_of_nonneg_left hj q.ht,mul_nonneg q.ht (mul_pos hE hB).le]
  let W := residual θ j l β
  obtain ⟨s,hs₀,hs₁⟩ : ∃ s : ℝ, |s| = 1 ∧ s * (W u - W y) = |W u - W y| := by
    rcases le_total 0 (W u - W y) with h'|h'
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h']⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h']⟩
  have hW : (y 4 - 5.83 * E) * B ≤ s * (W u - W y) := by
    have ax := abs_sub (W x - W y) (W x - W y - obs y 4 x)
    rw [sub_sub_cancel,hx'] at ax
    unfold W at *
    linarith only [ax,hu',hv,hC,corr x hx,hs₁]
  have hi : (y 4 - 8.66 * E) * B ≤ s * obs y 4 u := by
    have ax := le_abs_self (s * (W u - W y - obs y 4 u))
    rw [abs_mul,hs₀,one_mul] at ax
    unfold W at *
    linarith only [ax,corr u hu,hW]
  obtain ⟨hstock,hga,hl⟩ := q.reserve_stock hk hm hE hy hS h hr₀ hT hp ho hh₀ hn
    hB hcap hX hY hC hj hH h₆ hu hs₀ hW
  let c := 0.9 * y 0 / E
  have hc : c ≤ 1 := (div_le_one hE).mpr (by linarith only [ha₀,hE])
  have hc' : c * E = 0.9 * y 0 := div_mul_cancel₀ _ hE.ne'
  have hG : -(s * obs y 0 u) ≤ c * outside y * B := by
    apply le_of_mul_le_mul_left _ hE
    linarith only [hstock,congrArg (fun t => t * outside y * B) hc']
  have ha : -(s * obs y 0 u) + M 6 ≤ (1.02 - c) * y 0 * B := by
    apply le_of_mul_le_mul_left _ hE
    unfold outside at hga
    linarith only [hga,
      congrArg (fun t => t * y 0 * B) hc',congrArg (fun t => t * y 0 * B) heq,
      mul_pos (mul_pos (hy.1 0) (hy.1 7)) hB,mul_pos (mul_pos hE (hy.1 0)) hB]
  have low (i : Filters.Index) : -(M i) ≤ s * obs y i u := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs₀,one_mul]
    exact (h i).bound u hu
  have ht : u 4 + u 5 + u 6 + u 7 = R := congrFun (hS.totals u hu) 1
  have ht' : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hr₁ : 0.70 * R - E ≤ y 4 := by
    linarith only [hp,ht',heq,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 7]
  have hlow : 14.84 * E * B ≤ s * obs y 4 u := by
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
  have ha : -((1.02 - c) * y 0 * B) ≤ s * (u 0 - y 0) := by
    norm_num [obs,Filters.read] at ha hh
    linarith only [hh,ha]
  have hy₀ : 1.4 * y 6 * B ≤ s * (u 6 - y 6) := by
    norm_num [obs,Filters.read] at hi hh
    linarith only [hi,hh,h₆,mul_le_mul_of_nonneg_right hr₁ hB.le,
      mul_le_mul_of_nonneg_right hr₀ hB.le,mul_le_mul_of_nonneg_right hp hB.le,
      mul_pos (hy.1 7) hB,mul_pos hE hB]
  have hyx : c * y 0 * y 6 * B ≤ s * (u 0 * u 6 - y 0 * y 6) := by
    rcases le_total (0.73 * y 0) (u 0) with htop | htop
    · linarith only [mul_le_mul_of_nonneg_left hy₀ (hS.nonneg u hu 0),
        mul_le_mul_of_nonneg_left ha (hy.1 6).le,
        mul_le_mul_of_nonneg_right htop (mul_pos (hy.1 6) hB).le,
        mul_pos (mul_pos (hy.1 0) (hy.1 6)) hB]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs₀ with hpos|hneg
    · linarith only [mul_le_mul_of_nonneg_left hy₀ (hS.nonneg u hu 0),
        mul_le_mul_of_nonneg_left ha (hy.1 6).le,
        mul_le_mul_of_nonneg_right (hl hpos) (mul_pos (hy.1 6) hB).le,
        mul_pos (mul_pos (hy.1 0) (hy.1 6)) hB]
    rw [hneg] at hy₀ ⊢
    linarith only [mul_le_mul_of_nonneg_left hy₀ (hy.1 0).le,
      mul_le_mul_of_nonneg_right (show u 0 ≤ y 0 by linarith only [htop,hy.1 0])
        (hS.nonneg u hu 6),
      mul_le_mul_of_nonneg_right hc (mul_pos (mul_pos (hy.1 0) (hy.1 6)) hB).le,
      mul_pos (mul_pos (hy.1 0) (hy.1 6)) hB]
  have he := q.output (E := E) (R := R) y
  rw [show velocity k m E R y = 0 from funext hy.2,show residual θ j l β 0 = 0 by
    simp [residual]] at he
  rw [q.output] at hs
  have h₀ : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have h₁ : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals u hu) 0
  have hid : m * (obs y 3 u + obs y 4 u) + β * k 8 * (u 0 * u 6 - y 0 * y 6) =
      -(w * obs y 0 u) + θ * j * k 5 * u 3 * (u 4 - y 4) := by
    norm_num [obs,Filters.read]
    linarith only [hs,he,congrArg (fun t => w * t) h₀,congrArg (fun t => w * t) h₁]
  have hf₀ : w * outside y = m * (productPool y + (y 3 + y 5)) + β * k 8 * y 0 * y 6 := by
    unfold outside productPool
    linarith only [he]
  have hθ := mul_nonneg (mul_nonneg (mul_nonneg q.ht q.hj) (hk 5).le) (hS.nonneg u hu 3)
  linarith only [congrArg (fun t => s * t) hid,congrArg (fun t => c * t * B) hf₀,
    mul_lt_mul_of_pos_left hf hm,mul_le_mul_of_nonneg_left hyx (mul_pos q.hb (hk 8)).le,
    mul_le_mul_of_nonneg_left hr hθ,mul_le_mul_of_nonneg_left (low 0) q.hw.le,
    mul_le_mul_of_nonneg_left hG q.hw.le]

/-- At a large residual peak the free output and removal flux both
move in the direction of the output displacement. -/
theorem BalanceRow.coincident_output {σ : ℝ} (q : BalanceRow k m E y n γ θ j l w β σ δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hr₀ : 35 * E ≤ R) (hp : y 6 + y 7 ≤ 0.30 * R)
    (ho : 15 * m ≤ k 10) (hh₀ : y 7 ≤ 0.01 * y 0) (hn : 7 ≤ n)
    (hT : M 2 ≤ 3 * (E * B)) (hcap : B ≤ 1.2)
    (hB : 0 < B) (hv : y 4 * B = M 4 + M 5)
    (hX : M 0 ≤ E * B) (hH : M 6 ≤ 0.064 * y 0 * B)
    (hY : M 3 ≤ 2 * (E * B)) (hC : M 5 ≤ 3 * (E * B))
    (hj : j * M 5 ≤ 0.75 * (E * B))
    : False := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ha : y 0 ≤ E := by linarith only [he,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have hE := (hy.1 0).trans_le ha
  apply q.reserve_output hk hm hy hS h hr₀ hp ho hh₀ hn hT hcap hB hv hX _ _ hY hC hj
  · linarith only [mul_le_mul_of_nonneg_left hH q.hn₀.le,mul_pos hE hB]
  linarith only [hH,mul_le_mul_of_nonneg_right ha hB.le,mul_pos hE hB]

end LeanTheory.CRN.Design.Critical.Driven
