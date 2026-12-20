/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowth
public import LeanTheory.Design.EnvZLoss
public import LeanTheory.Design.EnvZFeasibility
public import LeanTheory.Design.EnvZBest

/-!
# Algebraic and equilibrium facts about the EnvZ–OmpR model

Species `x 0, …, x 7` are `(a, z, t, p, r, c, y, h)`; the paper's rate `k_i` is `k (i-1)`.

* `closed_balances`: at zero dilution, `x` is a zero of the mass-action field iff six
  reaction balances hold (`closed_steady_iff`: the same for `Steady k 0 E I`, whose totals
  are then free).
* `closed_unique`: for positive rates, two positive steady states with the same EnvZ and
  OmpR totals coincide (the enzyme total is strictly increasing in `a`).
* `growth_free_twin`: pure growth and the growth-free loss (decay `1`,
  `rev5 = (k₄+k₅)/k₄`) have the same sensor and regulator weights, hence the same
  leading coefficient `coeff k E` for every `E`.
* `jacobian_identity`, `jacobian_inequalities`: the identity
  `C F W G J M = B U L V((O+m)M + mT)` and the three inequalities
  `B U L O ≤ C F W`, `B L O ≤ C W`, `A C F G J M ≤ B U L V (M+m)` among the entries of
  the reduced Jacobian, for any dilution `m ≥ 0`; `jacobian_inequalities_steady` derives
  them from `Steady` with `m > 0`.
* `unit_bound`: at unit rates, `0 < m ≤ 1`, `E = 1`, `I ≤ 1`, every positive equilibrium
  satisfies `2a ≤ 1 - p ≤ 6a`.

The boundary steady state `![0,0,0,E,0,0,I,0]` is `envz_boundary_steady` in
`LeanTheory.Design.ACRBoundary` and is not repeated here.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth

/-! ### Closed system -/

/-- **Closed balances**: at zero dilution the steady-state equations are six balances. -/
theorem closed_balances (k : Fin 11 → ℝ) (x : Fin 8 → ℝ) :
    envzNet.massActionField k x = 0 ↔
      (k 9 + k 10) * x 7 = k 8 * x 0 * x 6 ∧
      k 1 * x 1 = k 0 * x 0 ∧
      (k 3 + k 4) * x 2 = k 2 * x 1 ∧
      k 7 * x 5 = k 10 * x 7 ∧
      k 5 * x 3 * x 4 = (k 6 + k 7) * x 5 ∧
      k 4 * x 2 = k 7 * x 5 := by
  rw [envz_field]
  constructor
  · intro H
    have e0 : -k 0 * x 0 + k 9 * x 7 + k 10 * x 7 + k 1 * x 1 - k 8 * x 0 * x 6 = 0 :=
      congrFun H 0
    have e2 : k 2 * x 1 - k 3 * x 2 - k 4 * x 2 = 0 := congrFun H 2
    have e3 : k 4 * x 2 - k 5 * x 3 * x 4 + k 6 * x 5 = 0 := congrFun H 3
    have e5 : k 5 * x 3 * x 4 - k 6 * x 5 - k 7 * x 5 = 0 := congrFun H 5
    have e6 : k 9 * x 7 + k 7 * x 5 - k 8 * x 0 * x 6 = 0 := congrFun H 6
    have e7 : -k 9 * x 7 - k 10 * x 7 + k 8 * x 0 * x 6 = 0 := congrFun H 7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [e7]
    · linarith only [e0, e7]
    · linarith only [e2]
    · linarith only [e6, e7]
    · linarith only [e5]
    · linarith only [e3, e5]
  · rintro ⟨hh, hz, ht, hc, hr, hp⟩
    funext i
    fin_cases i <;> simp <;> linarith

/-- At zero dilution `Steady` is just a zero of the field: the totals `E, I` are free. -/
theorem closed_steady_iff (k : Fin 11 → ℝ) (E I : ℝ) (x : Fin 8 → ℝ) :
    Steady k 0 E I x ↔ envzNet.massActionField k x = 0 := by
  simp [Steady, funext_iff]

/-- One direction of uniqueness: a larger `a` forces a larger EnvZ total. -/
theorem closed_enzyme_lt {k : Fin 11 → ℝ} (hk : ∀ i, 0 < k i) {x x' : Fin 8 → ℝ}
    (hx : envzNet.IsPosSteadyState k x) (hx' : envzNet.IsPosSteadyState k x')
    (hI : x 4 + x 5 + x 6 + x 7 = x' 4 + x' 5 + x' 6 + x' 7) (ha : x 0 < x' 0) :
    x 0 + x 1 + x 2 + x 3 + x 5 + x 7 < x' 0 + x' 1 + x' 2 + x' 3 + x' 5 + x' 7 := by
  obtain ⟨h7, h1, h2, h5, h3, -⟩ := (closed_balances k x).1 hx.2
  obtain ⟨h7', h1', h2', h5', h3', -⟩ := (closed_balances k x').1 hx'.2
  have hy := envz_steady_OmpRP hk hx
  have hy' := envz_steady_OmpRP hk hx'
  have hY : 0 < x 6 := hx.1 6
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3; have k4 := hk 4
  have k5 := hk 5; have k6 := hk 6; have k7 := hk 7; have k8 := hk 8; have k9 := hk 9
  have k10 := hk 10
  have hz : x 1 < x' 1 := by
    apply lt_of_mul_lt_mul_left _ k1.le
    rw [h1, h1']
    exact mul_lt_mul_of_pos_left ha k0
  have ht : x 2 < x' 2 := by
    apply lt_of_mul_lt_mul_left _ (add_pos k3 k4).le
    rw [h2, h2']
    exact mul_lt_mul_of_pos_left hz k2
  have hh : x 7 < x' 7 := by
    apply lt_of_mul_lt_mul_left _ (add_pos k9 k10).le
    rw [h7, h7', show x' 6 = x 6 by rw [hy, hy']]
    have := mul_lt_mul_of_pos_left ha (mul_pos k8 hY)
    linarith
  have hc : x 5 < x' 5 := by
    apply lt_of_mul_lt_mul_left _ k7.le
    rw [h5, h5']
    exact mul_lt_mul_of_pos_left hh k10
  have hr : x' 4 < x 4 := by
    rw [hy] at hI; rw [hy'] at hI; linarith
  have hpr : x 3 * x 4 < x' 3 * x' 4 := by
    apply lt_of_mul_lt_mul_left _ k5.le
    rw [← mul_assoc, ← mul_assoc, h3, h3']
    exact mul_lt_mul_of_pos_left hc (add_pos k6 k7)
  have hp : x 3 < x' 3 := by
    apply lt_of_mul_lt_mul_right _ (hx.1 4).le
    calc x 3 * x 4 < x' 3 * x' 4 := hpr
      _ < x' 3 * x 4 := mul_lt_mul_of_pos_left hr (hx'.1 3)
  linarith

/-- **Uniqueness at zero dilution**: positive steady states with equal EnvZ and OmpR totals
are equal. -/
theorem closed_unique {k : Fin 11 → ℝ} (hk : ∀ i, 0 < k i) {x x' : Fin 8 → ℝ}
    (hx : envzNet.IsPosSteadyState k x) (hx' : envzNet.IsPosSteadyState k x')
    (hE : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = x' 0 + x' 1 + x' 2 + x' 3 + x' 5 + x' 7)
    (hI : x 4 + x 5 + x 6 + x 7 = x' 4 + x' 5 + x' 6 + x' 7) : x = x' := by
  have ha : x 0 = x' 0 := by
    rcases lt_trichotomy (x 0) (x' 0) with h | h | h
    · exact absurd hE (closed_enzyme_lt hk hx hx' hI h).ne
    · exact h
    · exact absurd hE (closed_enzyme_lt hk hx' hx hI.symm h).ne'
  obtain ⟨h7, h1, h2, h5, -, -⟩ := (closed_balances k x).1 hx.2
  obtain ⟨h7', h1', h2', h5', -, -⟩ := (closed_balances k x').1 hx'.2
  have hy : x 6 = x' 6 := (envz_steady_OmpRP hk hx).trans (envz_steady_OmpRP hk hx').symm
  have hz : x 1 = x' 1 := mul_left_cancel₀ (hk 1).ne' (by rw [h1, h1', ha])
  have ht : x 2 = x' 2 := mul_left_cancel₀ (add_pos (hk 3) (hk 4)).ne' (by rw [h2, h2', hz])
  have hh : x 7 = x' 7 :=
    mul_left_cancel₀ (add_pos (hk 9) (hk 10)).ne' (by rw [h7, h7', ha, hy])
  have hc : x 5 = x' 5 := mul_left_cancel₀ (hk 7).ne' (by rw [h5, h5', hh])
  have hr : x 4 = x' 4 := by linarith
  have hp : x 3 = x' 3 := by linarith
  funext i
  fin_cases i <;> assumption

/-! ### Growth-free twin -/

/-- Pure growth. -/
def pureGrowth : Loss := ⟨1, 0, 0, 0, 0⟩

/-- The growth-free loss: decay `1` and `rev5 = (k₄+k₅)/k₄` (paper indexing). -/
def growthFree (k : Fin 11 → ℝ) : Loss := ⟨0, 1, (k 3 + k 4) / k 3, 0, 0⟩

/-- **Growth-free twin**: pure growth and the growth-free loss have equal sensor and
regulator weights (both `1`) and hence the same coefficient for every `E`. -/
theorem growth_free_twin {k : Fin 11 → ℝ} (hk : ∀ i, 0 < k i) :
    pureGrowth.sensor k = 1 ∧ (growthFree k).sensor k = 1 ∧
    pureGrowth.regulator = 1 ∧ (growthFree k).regulator = 1 ∧
    ∀ E, pureGrowth.coeff k E = (growthFree k).coeff k E := by
  have k3 := hk 3; have k4 := hk 4
  have hs : (growthFree k).sensor k = 1 := by
    simp only [Loss.sensor, growthFree, Loss.frac]
    field_simp
    ring
  have hs' : pureGrowth.sensor k = 1 := by simp [Loss.sensor, pureGrowth]
  have hr : (growthFree k).regulator = 1 := by simp [Loss.regulator, growthFree]
  have hr' : pureGrowth.regulator = 1 := by simp [Loss.regulator, pureGrowth]
  refine ⟨hs', hs, hr', hr, fun E => ?_⟩
  simp only [Loss.coeff, Loss.forcing, hs, hs', hr, hr']

/-! ### Jacobian inequalities -/

/-- The polynomial identity `C F W G J M = B U L V((O+m)M + mT)` behind the Jacobian
inequalities, with `U = D+F+m`, `T = N+O+m`, `W = (A+m)T + mL`, `V = G(J+m) + m(I+J+m)`. -/
theorem jacobian_identity {A B C D F G I J L M N O m a z t p c y h : ℝ} (ha : 0 < a)
    (e1 : L * a = (N + O + m) * h) (e2 : M * y = L * a)
    (e3 : B * z = (A + m) * a + m * h) (e4 : (D + F + m) * t = C * z)
    (e5 : J * c = (O + m) * h + m * y) (e6 : G * p = (I + J + m) * c)
    (e7 : F * t = (J + m) * c + m * p) :
    C*F*((A+m)*(N+O+m)+m*L)*G*J*M =
      B*(D+F+m)*L*(G*(J+m)+m*(I+J+m))*((O+m)*M+m*(N+O+m)) := by
  have hz : B*z*(N+O+m) = ((A+m)*(N+O+m)+m*L)*a := by
    linear_combination (N+O+m)*e3 - m*e1
  have ht : G*F*t = (G*(J+m)+m*(I+J+m))*c := by
    linear_combination G*e7 + m*e6
  have hc : J*c*M*(N+O+m) = ((O+m)*M+m*(N+O+m))*L*a := by
    linear_combination M*(N+O+m)*e5 - (O+m)*M*e1 + m*(N+O+m)*e2
  apply mul_right_cancel₀ ha.ne'
  linear_combination -C*F*G*J*M*hz - B*F*G*J*M*(N+O+m)*e4 +
    B*(D+F+m)*J*M*(N+O+m)*ht + B*(D+F+m)*(G*(J+m)+m*(I+J+m))*hc

/-- **Jacobian inequalities** for any dilution `m ≥ 0`, from the equilibrium identities. -/
theorem jacobian_inequalities {A B C D F G I J L M N O m a z t p c y h : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hF : 0 < F) (hG : 0 < G) (hI : 0 < I) (hJ : 0 < J)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hO : 0 < O)
    (hm : 0 ≤ m) (ha : 0 < a)
    (e1 : L * a = (N + O + m) * h) (e2 : M * y = L * a)
    (e3 : B * z = (A + m) * a + m * h) (e4 : (D + F + m) * t = C * z)
    (e5 : J * c = (O + m) * h + m * y) (e6 : G * p = (I + J + m) * c)
    (e7 : F * t = (J + m) * c + m * p) :
    B*(D+F+m)*L*O ≤ C*F*((A+m)*(N+O+m)+m*L) ∧
    B*L*O ≤ C*((A+m)*(N+O+m)+m*L) ∧
    A*C*F*G*J*M ≤ B*(D+F+m)*L*(G*(J+m)+m*(I+J+m))*(M+m) := by
  have eq := jacobian_identity ha e1 e2 e3 e4 e5 e6 e7
  set U := D+F+m
  set T := N+O+m
  set W := (A+m)*T+m*L
  set V := G*(J+m)+m*(I+J+m)
  have hU : 0 < U := by positivity
  have hT : 0 < T := by positivity
  have hV : 0 < V := by positivity
  have first : B*U*L*O ≤ C*F*W := by
    apply le_of_mul_le_mul_right _ (show 0 < G*J*M by positivity)
    have hv : G*J ≤ V := by
      linarith only [mul_nonneg hG.le hm, mul_nonneg hm (show 0 ≤ I+J+m by positivity)]
    have ho : O*M ≤ (O+m)*M+m*T := by
      linarith only [mul_nonneg hm hM.le, mul_nonneg hm hT.le]
    calc B*U*L*O*(G*J*M) = B*U*L*(G*J)*(O*M) := by ring
      _ ≤ B*U*L*V*((O+m)*M+m*T) := by gcongr
      _ = C*F*W*(G*J*M) := by rw [← eq]; ring
  refine ⟨first, ?_, ?_⟩
  · have hW : 0 ≤ C*W := by
      apply le_of_mul_le_mul_left _ hF
      nlinarith [mul_pos (mul_pos (mul_pos hB hU) hL) hO]
    apply le_of_mul_le_mul_left _ hU
    calc U*(B*L*O) = B*U*L*O := by ring
      _ ≤ C*F*W := first
      _ = F*(C*W) := by ring
      _ ≤ U*(C*W) := by gcongr; linarith
  · apply le_of_mul_le_mul_right _ hT
    have hw : A*T ≤ W := by
      linarith only [mul_nonneg hm hL.le, mul_nonneg hm hT.le]
    have ho : (O+m)*M+m*T ≤ (M+m)*T := by
      simp only [T]; linarith only [mul_nonneg hN.le hM.le]
    calc A*C*F*G*J*M*T = C*F*(A*T)*G*J*M := by ring
      _ ≤ C*F*W*G*J*M := by gcongr
      _ = B*U*L*V*((O+m)*M+m*T) := eq
      _ ≤ B*U*L*V*((M+m)*T) := by gcongr
      _ = _ := by ring

/-- The Jacobian inequalities at a positive steady state with dilution `m > 0`, with
`A..O` the rate combinations `k₁, k₂, k₃, k₄, k₅, k₆ r, k₆ p, k₇, k₈, k₉ y, k₉ a, k₁₀, k₁₁`. -/
theorem jacobian_inequalities_steady {k : Fin 11 → ℝ} {m E I a z T p r c y h : ℝ}
    (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : PositiveSteady k m E I ![a, z, T, p, r, c, y, h]) :
    k 1*(k 3+k 4+m)*(k 8*y)*k 10 ≤
      k 2*k 4*((k 0+m)*(k 9+k 10+m)+m*(k 8*y)) ∧
    k 1*(k 8*y)*k 10 ≤ k 2*((k 0+m)*(k 9+k 10+m)+m*(k 8*y)) ∧
    k 0*k 2*k 4*(k 5*r)*k 7*(k 8*a) ≤
      k 1*(k 3+k 4+m)*(k 8*y)*((k 5*r)*(k 7+m)+m*(k 6+k 7+m))*(k 8*a+m) ∧
    k 2*k 4*((k 0+m)*(k 9+k 10+m)+m*(k 8*y))*(k 5*r)*k 7*(k 8*a) =
      k 1*(k 3+k 4+m)*(k 8*y)*((k 5*r)*(k 7+m)+m*(k 6+k 7+m))*
        ((k 10+m)*(k 8*a)+m*(k 9+k 10+m)) := by
  obtain ⟨hpos, hs⟩ := hx
  obtain ⟨b1, b2, b3, b4, b5, b6, -, -⟩ := (balances hm).1 hs
  have ha : 0 < a := hpos 0
  have hr : 0 < r := hpos 4
  have hy : 0 < y := hpos 6
  have e1 : k 8*y*a = (k 9+k 10+m)*h := by linarith
  have e2 : k 8*a*y = k 8*y*a := by ring
  have e6 : k 5*r*p = (k 6+k 7+m)*c := by linarith
  have := hk 1; have := hk 2; have := hk 3; have := hk 4; have := hk 5; have := hk 6
  have := hk 7; have := hk 8; have := hk 9; have := hk 10
  obtain ⟨i1, i2, i3⟩ := jacobian_inequalities (A := k 0) (I := k 6) (hk 1) (hk 2) (hk 3)
    (hk 4) (by positivity) (hk 6) (hk 7) (by positivity) (by positivity) (hk 9) (hk 10)
    hm.le ha e1 e2 b2 b3 b4 e6 b6
  exact ⟨i1, i2, i3, jacobian_identity ha e1 e2 b2 b3 b4 e6 b6⟩

/-! ### Unit rates -/

/-- **Unit-rate bound**: at unit rates with `0 < m ≤ 1`, `E = 1` and `I ≤ 1`, every positive
equilibrium satisfies `2a ≤ 1 - p ≤ 6a`. -/
theorem unit_bound {m I : ℝ} {x : Fin 8 → ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hI : I ≤ 1)
    (hx : PositiveSteady (fun _ => 1) m 1 I x) :
    2 * x 0 ≤ 1 - x 3 ∧ 1 - x 3 ≤ 6 * x 0 := by
  have hx8 : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨hpos, hs⟩ := hx
  rw [hx8, balances hm] at hs
  obtain ⟨b1, b2, b3, b4, b5, b6, bE, bI⟩ := hs
  have pa := hpos 0; have pz := hpos 1; have pt := hpos 2; have pp := hpos 3
  have pr := hpos 4; have pc := hpos 5; have py := hpos 6; have ph := hpos 7
  set a := x 0; set z := x 1; set t := x 2; set p := x 3
  set c := x 5; set y := x 6; set h := x 7
  norm_num at b1 b2 b3 b4 b5 b6
  -- b1 : (1+1+m)*h = a*y, b2 : z = (1+m)*a+m*h, b3 : (1+1+m)*t = z,
  -- b4 : c = (1+m)*h+m*y, b6 : t = (1+m)*c+m*p
  have hy1 : y ≤ 1 := by linarith
  have hsum : 1 - p = a + z + t + c + h := by linarith
  have hmh := mul_pos hm ph
  have hma := mul_pos hm pa
  constructor
  · nlinarith
  · have hh : 2 * h ≤ a := by nlinarith [mul_le_mul_of_nonneg_left hy1 pa.le]
    have htc : (1+m)*(t+c) ≤ z := by nlinarith [mul_pos hm pp]
    have hmh2 : m*h ≤ h := by nlinarith
    have htc2 : t + c ≤ a + h := by
      apply le_of_mul_le_mul_left _ (show 0 < 1 + m by linarith)
      nlinarith
    nlinarith



/-- **Unit rates.** With all rate constants equal to `1`, `K(E) = 2(E+1)²/E` and the optimal
abundance `E₀` is `1`. -/
theorem unit_K {E : ℝ} (hE : 0 < E) :
    K (fun _ => 1) E = 2 * (E + 1) ^ 2 / E ∧
      LeanTheory.CRN.Design.Growth.star (fun _ : Fin 11 => (1 : ℝ)) = 1 := by
  have hY : Y (fun _ : Fin 11 => (1 : ℝ)) = 1 := by norm_num [Y, envzACRValue]
  refine ⟨?_, ?_⟩
  · rw [K, hY]
    field_simp
    ring
  · rw [LeanTheory.CRN.Design.Growth.star, hY]
    norm_num

/-- **The two models of `ambiguity` in closed form.** Unit rates with mixed loss
`M = L = 1`, and `k₆ = 1/2` with pure growth, both have coefficient `2(E+1)(E+2)/E`. -/
theorem ambiguity_closed {E : ℝ} (hE : 0 < E) :
    (⟨1, 1, 0, 0, 0⟩ : Loss).coeff (fun _ => 1) E = 2 * (E + 1) * (E + 2) / E ∧
      (⟨1, 0, 0, 0, 0⟩ : Loss).coeff ![1, 1, 1, 1, 1, 1/2, 1, 1, 1, 1, 1] E =
        2 * (E + 1) * (E + 2) / E := by
  have hk : ∀ i, 0 < (![1, 1, 1, 1, 1, 1/2, 1, 1, 1, 1, 1] : Fin 11 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [Loss.coeff_eq _ (fun _ => zero_lt_one) hE]
    norm_num [Loss.sensor, Loss.regulator, Loss.frac, Y, envzACRValue]
    field_simp
  · rw [Loss.coeff_eq _ hk hE]
    norm_num [Loss.sensor, Loss.regulator, Loss.frac, Y, envzACRValue]
    field_simp

end LeanTheory.CRN.Design.Growth
