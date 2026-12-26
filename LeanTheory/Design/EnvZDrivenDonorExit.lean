/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZDrivenThroughputGlobal

/-! # Cancelling ATP production against the donor equation -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Driven

open Phase Sensor Filters Damping Set

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : State}
  {S : Set State} {M : Filters.Index → ℝ}
  {n γ θ j l w β : ℝ}
  {B : ℝ}
variable {s δ D : ℝ}



/-- Equilibrium transfer rate per unit of free and complexed donor. -/
def donorExit (k : Fin 11 → ℝ) (m r : ℝ) :=
  k 7 * (k 5 * r) / (k 5 * r + k 6 + k 7 + m)

/-- The transfer correction in the balance is at most a quarter
of the total donor and regulator error. -/
theorem BalanceRow.donor_quarter (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hY : M 3 ≤ 2 * D) :
    j * M 5 ≤ 0.75 * D := by
  let L := k 5 * y 4 + k 6 + k 7 + m
  let g := k 7 * (k 5 * y 4) / L
  have ht := mul_pos (hk 5) (hy.1 4)
  have hL : 0 < L := add_pos (add_pos (add_pos ht (hk 6)) (hk 7)) hm
  have hg : 0 < g := div_pos (mul_pos (hk 7) ht) hL
  have h₁ : 4 * g ≤ L := by
    unfold g
    rw [← mul_div_assoc,div_le_iff₀ hL]
    have hs : k 5 * y 4 + k 7 ≤ L := by unfold L; linarith only [hk 6,hm]
    linarith only [sq_nonneg (k 5 * y 4 - k 7),mul_self_le_mul_self (add_pos ht (hk 7)).le hs]
  have he : j * L = k 7 := q.je
  have hc : k 7 * M 5 ≤ g * (M 3 + E * V / y 4) := (free_input hk hm hy hS h hp hv).1
  apply le_of_mul_le_mul_left _ hL
  linarith only [hc,mul_le_mul_of_nonneg_left hW hg.le,mul_le_mul_of_nonneg_left hY hg.le,
    congrArg (fun t => t * M 5) he,mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ D by linarith only [(h 3).pos,hY])]

/-- The coefficient of the corrected donor compensates exactly for ATP supply. -/
def exitRow (n γ j b : ℝ) (x : State) :=
  γ * x 2 - n * (x 0 + x 7) + b * (x 3 + x 5 - j * x 5)

/-- At the steady transfer gain the derivative has no ATP forcing. -/
theorem BalanceRow.exit_drift (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hy : Growth.PositiveSteady k m E R y)
    {b : ℝ} (hb : b * k 4 = γ * (k 3 + k 4 - k 0)) (x : State) :
    exitRow n γ j b (velocity k m E R x) =
      -(k 0 + m) * (exitRow n γ j b x - exitRow n γ j b y) +
      b * ((k 0 - j * (k 5 * y 4)) * obs y 3 x -
        (k 0 + m) * (j * obs y 5 x) - j * k 5 * x 3 * (x 4 - y 4)) -
      n * k 0 * obs y 6 x := by
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₇
  norm_num [exitRow,velocity,envz_field,obs,Filters.read]
  linarith only [congrArg (fun t => n*t) h₀,congrArg (fun t => n*t) h₇,
    congrArg (fun t => γ*t) h₂,congrArg (fun t => b*t) h₃,congrArg (fun t => b*(1-j)*t) h₅,
    congrArg (fun t => (x 1-y 1)*t) q.hn,congrArg (fun t => (x 2-y 2)*t) hb,
    congrArg (fun t => b*(x 5-y 5)*t) q.je]


/-- Bound the whole donor and nucleotide correction, retaining the
cancellation between the donor and ADP errors. -/
theorem BalanceRow.exit_cost (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hY : M 3 ≤ 2 * D)
    (ha : k 0 ≤ k 3 + k 4) (hg : 3 * donorExit k m (y 4) ≤ 4 * k 0)
    {x : State} (hx : x ∈ S) :
    |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ 3.5 * D + n * M 6 := by
  let b := γ * (k 3 + k 4 - k 0) / k 4
  let g := j * (k 5 * y 4)
  let L := k 0 + m
  have hL : 0 < L := add_pos (hk 0) hm
  have hD : 0 ≤ D := by linarith only [hY,(h 3).pos]
  have hγ := q.hl.trans q.lg
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hγ (sub_nonneg.mpr ha)) (hk 4).le
  have hb' : b ≤ 1 := by
    apply (div_le_one (hk 4)).mpr
    linarith only [q.hg,mul_nonneg hγ (hk 0).le,mul_nonneg hγ hm.le]
  have hbe : b * k 4 = γ * (k 3 + k 4 - k 0) := div_mul_cancel₀ _ (hk 4).ne'
  have hj := q.donor_quarter hk hm hy hS h hp hv hW hY
  have hg₀ : 0 ≤ g := mul_nonneg q.hj (mul_pos (hk 5) (hy.1 4)).le
  have hg' : donorExit k m (y 4) = g := by
    apply (div_eq_iff (add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6))
      (hk 7)) hm).ne').mpr
    unfold g
    linarith only [congrArg (fun t => t * (k 5 * y 4)) q.je]
  have hgain : 2 * |k 0 - g| + g ≤ 2 * L := by
    unfold L
    rcases le_total (k 0) g with h₀|h₀
    · rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
      linarith only [hg,hg',hm]
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith only [hg₀,hm]
  obtain ⟨u,hu,hu',hs⟩ := test_linear hS hx y (exitRow n γ j b)
    (by unfold exitRow; fun_prop) (by
      intro p v h'
      have hi := hasDerivAt_pi.mp h'
      exact (((hi 2).const_mul γ).sub (((hi 0).add (hi 7)).const_mul n)).add
        ((((hi 3).add (hi 5)).sub ((hi 5).const_mul j)).const_mul b))
  rw [q.exit_drift hy hbe] at hs
  have hc (v) (h' : v ∈ S) : |j * obs y 5 v| ≤ 0.75 * D := by
    rw [abs_mul,abs_of_nonneg q.hj]
    exact (mul_le_mul_of_nonneg_left ((h 5).bound v h') q.hj).trans hj
  have hr : |j * k 5 * u 3 * (u 4 - y 4)| ≤ g * D := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg q.hj (hk 5).le) (hS.nonneg u hu 3))]
    have hi := mul_le_mul (hp u hu) (hv u hu) (abs_nonneg _) ((hS.nonneg u hu 3).trans (hp u hu))
    unfold g
    linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg q.hj (hk 5).le),
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (hy.1 4)).mp hW) (mul_nonneg q.hj (hk 5).le)]
  have hi : |(k 0 - g) * obs y 3 u - L * (j * obs y 5 u) -
      j * k 5 * u 3 * (u 4 - y 4)| ≤ L * (2.75 * D) := by
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) hr).trans
    rw [abs_mul,abs_mul L,abs_of_pos hL]
    linarith only [mul_le_mul_of_nonneg_left (((h 3).bound u hu).trans hY) (abs_nonneg (k 0-g)),
      mul_le_mul_of_nonneg_left (hc u hu) hL.le,mul_le_mul_of_nonneg_right hgain hD]
  have hz : |exitRow n γ j b x - exitRow n γ j b y| ≤ b * (2.75 * D) + n * M 6 := by
    apply hu'.trans
    apply le_of_mul_le_mul_left _ hL
    have he : L * (exitRow n γ j b u - exitRow n γ j b y) =
        b * ((k 0 - g) * obs y 3 u - L * (j * obs y 5 u) -
          j * k 5 * u 3 * (u 4 - y 4)) - n * k 0 * obs y 6 u := by
      unfold L g
      linarith only [hs]
    rw [← abs_of_pos hL,← abs_mul,he,abs_of_pos hL]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hb,abs_mul (n*k 0),abs_of_pos (mul_pos q.hn₀ (hk 0))]
    have hk₀ : k 0 ≤ L := le_add_of_nonneg_right hm.le
    linarith only [mul_le_mul_of_nonneg_left hi hb,
      mul_le_mul_of_nonneg_left ((h 6).bound u hu) (mul_pos q.hn₀ (hk 0)).le,
      mul_le_mul_of_nonneg_right hk₀ (mul_nonneg q.hn₀.le (h 6).pos)]
  rw [show obs y 3 x + (γ * obs y 2 x - n * obs y 0 x) =
    exitRow n γ j b x - exitRow n γ j b y + (1-b)*obs y 3 x + b*(j*obs y 5 x) by
      norm_num [exitRow,obs,Filters.read]; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hz le_rfl)) le_rfl).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb'),abs_mul b,abs_of_nonneg hb]
  linarith only [mul_le_mul_of_nonneg_left (((h 3).bound x hx).trans hY) (sub_nonneg.mpr hb'),
    mul_le_mul_of_nonneg_left (hc x hx) hb,mul_le_mul_of_nonneg_right hb' hD]


/-- The ATP term in the stock equation can be split between the
corrected donor observable and the slower nucleotide contrast. -/
theorem BalanceRow.exit_stock (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (ha : k 0 ≤ k 3 + k 4) (hB : 0 ≤ B)
    (hc : ∀ x ∈ S, |obs y 3 x + (γ * obs y 2 x - n * obs y 0 x)| ≤ B + n * M 6) :
    (1 + n) * (M 0 - M 6) ≤ B := by
  rcases le_total (M 0) (M 6) with h₀|h₀
  · exact (mul_nonpos_of_nonneg_of_nonpos (add_pos zero_lt_one q.hn₀).le
      (sub_nonpos.mpr h₀)).trans hB
  obtain ⟨x,hx,hx',hs⟩ := at_peak hS (h 0)
  rw [equation hm hy hS x hx] at hs
  norm_num [rhs] at hs
  have hn := q.hn₀
  have hR := q.stock_contrast hk hm hy hS h ha
    (le_refl (n * (M 0 - M 6))) (mul_nonneg hn.le (sub_nonneg.mpr h₀)) x hx
  let L := k 0 + m
  have hL := add_pos (hk 0) hm
  have he : n * (L + k 1 + k 2) * obs y 0 x =
      n * k 0 * obs y 6 x - n * k 1 * (obs y 3 x + (γ * obs y 2 x - n * obs y 0 x))
        - (1-γ) * k 2 * (γ * obs y 2 x - n * obs y 0 x) := by
    unfold L
    linarith only [congrArg (fun t => n*t) hs,
      congrArg (fun t => n * k 1 * t) (conservation hm hy hS hx),
      congrArg (fun t => ((1-γ) * obs y 2 x + n * obs y 0 x) * t) q.hn]
  have hi := (congrArg abs he).le.trans ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
  have hK : 0 < L + k 1 + k 2 := add_pos (add_pos hL (hk 1)) (hk 2)
  have hγ := mul_nonneg (sub_nonneg.mpr q.g1) (hk 2).le
  rw [abs_mul,abs_of_pos (mul_pos hn hK),hx',abs_mul (n*k 0),abs_of_pos (mul_pos hn (hk 0)),
    abs_mul (n*k 1),abs_of_pos (mul_pos hn (hk 1)),abs_mul ((1-γ)*k 2),abs_of_nonneg hγ] at hi
  unfold L at hi
  apply le_of_mul_le_mul_left _ (mul_pos hn (hk 1))
  linarith only [hi,mul_le_mul_of_nonneg_left hR hγ,
    mul_le_mul_of_nonneg_left (hc x hx) (mul_pos hn (hk 1)).le,
    mul_le_mul_of_nonneg_left ((h 6).bound x hx) (mul_pos hn (hk 0)).le,
    mul_le_mul_of_nonneg_left h₀ (mul_pos hn (hk 0)).le,
    mul_nonneg (mul_pos hn hm).le (h 0).pos,
    mul_nonneg (mul_pos hn (hk 1)).le (h 6).pos,
    congrArg (fun t => n * M 0 * t) q.hn]


/-- At effective donor exit below four thirds of ADP release, the
competition-weighted ADP occupancy is bounded by the donor pool. -/
theorem BalanceRow.donor_amount (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hg : 3 * donorExit k m (y 4) ≤ 4 * k 0) :
    3 * n * y 0 ≤ 4 * (y 3 + y 5) := by
  have h₀ := hy.2 0
  have h₂ := hy.2 2
  have h₃ := hy.2 3
  have h₅ := hy.2 5
  have h₇ := hy.2 7
  norm_num [envz_field] at h₀ h₂ h₃ h₅ h₇
  have he : donorExit k m (y 4) = j * (k 5 * y 4) := by
    apply (div_eq_iff (add_pos (add_pos (add_pos (mul_pos (hk 5) (hy.1 4)) (hk 6))
      (hk 7)) hm).ne').mpr
    linarith only [congrArg (fun t => t * (k 5 * y 4)) q.je]
  have hi : n * ((k 0 + m) * y 0 + m * y 7) =
      (donorExit k m (y 4) + m) * (y 3 + y 5) := by
    rw [he]
    linarith only [congrArg (fun t => n*t) h₀,congrArg (fun t => n*t) h₇,
      congrArg (fun t => γ*t) h₂,congrArg (fun t => t*y 1) q.hn,
      congrArg (fun t => t*y 2) q.hg,h₃,h₅,congrArg (fun t => j*t) h₅,
      congrArg (fun t => t*y 5) q.je]
  apply le_of_mul_le_mul_left _ (add_pos (hk 0) hm)
  have hu := add_pos (hy.1 3) (hy.1 5)
  linarith only [hi,mul_le_mul_of_nonneg_right hg hu.le,mul_pos hm hu,
    mul_pos (mul_pos q.hn₀ hm) (hy.1 7)]

/-- The corrected donor supplies the same peak estimates for arbitrarily
large ATP throughput. -/
theorem BalanceRow.exit_control (q : BalanceRow k m E y n γ θ j l w β s δ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : Growth.PositiveSteady k m E R y)
    (hS : Core k m E R S) (h : ∀ i, Peak S (obs y i) (M i))
    (hp : ∀ x ∈ S, x 3 ≤ E) {V : ℝ} (hv : ∀ x ∈ S, |x 4 - y 4| ≤ V)
    (hW : E * V / y 4 ≤ D) (hY : M 3 ≤ 2 * D)
    (ha : k 0 ≤ k 3 + k 4) (hg : 3 * donorExit k m (y 4) ≤ 4 * k 0)
    (hr : 35 * E ≤ R) (hl : 0.24 * R ≤ y 6 + y 7) (hh : y 7 ≤ 0.0625 * y 0)
    (hn : 4 ≤ n) (hD : 0 < D) (hV : E * M 4 ≤ y 4 * D) :
    M 0 < D ∧ M 6 ≤ 0.28 * D ∧
      ∀ x ∈ S, |γ * obs y 2 x - n * obs y 0 x| ≤ 4.7 * D := by
  have hc := q.exit_stock hk hm hy hS h ha (by positivity : 0 ≤ 3.5 * D)
    (fun _ hx => q.exit_cost hk hm hy hS h hp hv hW hY ha hg hx)
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E :=
    congrFun (equilibrium_totals hm y hy.2) 0
  have ht : y 4 + y 5 + y 6 + y 7 = R := congrFun (equilibrium_totals hm y hy.2) 1
  have hR : 0 < R := by linarith only [hr,he,hy.1 0,hy.1 1,hy.1 2,hy.1 3,hy.1 5,hy.1 7]
  have h₄ : y 4 ≤ 0.76 * R := by linarith only [ht,hl,hy.1 5]
  have hv₀ : n * y 0 * M 4 ≤ R * (1.02 * D) := by
    have hi : 3 * n * y 0 ≤ 4 * E := by
      linarith only [q.donor_amount hk hm hy hg,he,hy.1 0,hy.1 1,hy.1 2,hy.1 7]
    linarith only [hV,mul_le_mul_of_nonneg_right hi (h 4).pos,
      mul_le_mul_of_nonneg_right h₄ hD.le,mul_pos hR hD]
  have h₀ : M 0 - M 6 ≤ 0.7 * D ∧ n * (M 0 - M 6) ≤ 3.5 * D := by
    rcases le_total (M 0) (M 6) with hh'|hh'
    · constructor <;> linarith only [hh',hD,mul_le_mul_of_nonneg_left hh' q.hn₀.le]
    constructor <;> linarith only [hc,hh',mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hh')]
  have hN := turnover_removal hk hm hy hS h hr hl hh q.hn₀
    (by positivity : 0 ≤ 3.5 * D) h₀.2 hv₀ (by positivity)
  have hH : M 6 ≤ 0.28 * D := by
    have hi : 1 * y 0 * M 4 ≤ R * (0.26 * D) := by
      linarith only [hv₀,mul_pos hR hD,mul_le_mul_of_nonneg_right hn
        (mul_nonneg (hy.1 0).le (h 4).pos)]
    have hm₁ := turnover_removal hk hm hy hS h hr hl hh zero_lt_one
      (by positivity : 0 ≤ 0.7 * D) (by linarith only [h₀.1]) hi (by positivity)
    linarith only [hm₁,hD]
  refine ⟨by linarith only [hH,hD,h₀.1],hH,?_⟩
  intro x hx
  linarith only [q.stock_contrast hk hm hy hS h ha h₀.2 (by positivity) x hx,hN,hD]

end LeanTheory.CRN.Design.Critical.Driven
