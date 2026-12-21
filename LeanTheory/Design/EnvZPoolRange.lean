/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPotential

/-! # Free regulator bounds from extrema of the compensated output -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Both regulator-bound complexes occupy sensor molecules. -/
def boundPool (y : Fin 8 → ℝ) := y 5 + y 7

/-- Additional upper range from the removal complex, after subtracting
one unit for the bound regulator in L. -/
def Potential.extra {q : Chain} {O : ℝ} (l : Potential q O) :=
  max 0 ((O + l.rate) / q.K - 1)

theorem Potential.extra_le {q : Chain} {O : ℝ} (l : Potential q O) (h : O ≤ q.K) :
    l.extra ≤ l.rate / q.K := by
  refine max_le (div_nonneg l.nonneg q.hK.le) ?_
  rw [add_div]
  linarith [(div_le_one q.hK).mpr h]

/-- Bounds on the potential and the occupied sensor pool. -/
theorem Potential.range {q : Chain} {O E R : ℝ} (l : Potential q O)
    (ho : 0 ≤ O) (_hK : O ≤ q.K) (y : Fin 8 → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : envzCons y = ![E, R]) :
    -E ≤ l.L y ∧ l.L y ≤ (l.a + l.extra) * E ∧
    0 ≤ boundPool y ∧ boundPool y ≤ E ∧ y 3 ≤ E := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  obtain ⟨ha,_,hc,hcp,hp,ht₁,ht₂⟩ := l.bounds ho
  have hh := div_nonneg (add_nonneg ho l.nonneg) q.hK.le
  have hu : (O + l.rate) / q.K - 1 ≤ l.extra := le_max_right _ _
  have hr : 0 ≤ l.extra := le_max_left _ _
  have hn (i : Fin 8) := hy i
  unfold L boundPool
  refine ⟨?_,?_,add_nonneg (hy 5) (hy 7),?_,?_⟩
  · linarith only [he,mul_nonneg ha (hn 0),mul_nonneg ha (hn 7),mul_nonneg hh (hn 7),
      mul_le_mul_of_nonneg_right ht₁ (hn 2),
      mul_le_mul_of_nonneg_right (hc.trans hcp) (hn 3),
      mul_le_mul_of_nonneg_right hc (hn 5),hn 0,hn 1]
  · have hz : y 0 + y 7 ≤ E := by linarith [hn 1,hn 2,hn 3,hn 5]
    linarith only [mul_le_mul_of_nonneg_left hz (add_nonneg ha hr),
      mul_le_mul_of_nonneg_right hu (hn 7),mul_nonneg hr (hn 0),
      mul_nonpos_of_nonneg_of_nonpos (hn 2) ht₂,
      mul_nonpos_of_nonneg_of_nonpos (hn 3) hp,
      mul_nonpos_of_nonneg_of_nonpos (hn 5) (hcp.trans hp)]
  · linarith [hn 0,hn 1,hn 2,hn 3]
  · linarith [hn 0,hn 1,hn 2,hn 5,hn 7]

/-- The coefficient multiplying the unphosphorylated pool at an extremum
is bounded by the phosphorylated fraction plus the sensor fraction. -/
theorem transfer_share (m E R y r p rate ρ : ℝ) (hm : 0 ≤ m)
    (hr : 0 < r) (hp : p ≤ E) (hl : 0 ≤ rate) (hw : rate * E ≤ m * (y + E))
    (ht : R ≤ r + y + E) (hρ : y + E ≤ ρ * R)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    rate * p / r ≤ ρ * (m + rate * p / r) := by
  have h₁ : rate * p / r * r ≤ m * (y + E) := by
    rw [div_mul_cancel₀ _ hr.ne']
    exact (mul_le_mul_of_nonneg_left hp hl).trans hw
  have h₂ : (1-ρ) * (y + E) ≤ ρ * r := by
    linarith only [hρ,mul_le_mul_of_nonneg_left ht hρ₀]
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hρ₁),
    mul_le_mul_of_nonneg_left h₂ hm]

/-- At an extremum of W, adding the deviation of L at any other state
costs at most its oscillation plus the transfer share of the sensor pool.
For M the whole sensor pool is charged. -/
theorem extremum (m q d ρ E B W L L₀ L₁ G G₀ G₁ : ℝ)
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hd : 0 ≤ d) (hpos : 0 < m + q + d)
    (hρ : 0 ≤ ρ) (hs : d ≤ ρ * (m + d)) (he : 0 ≤ E)
    (hl : |L₁ - L| ≤ B) (hl₀ : |L₁ - L₀| ≤ B)
    (hg : |G - G₀| ≤ E) (hg₁ : |G₁ - G₀| ≤ E) (hg₂ : |G₁ - G| ≤ E)
    (hw : (m + q + d) * W = -q * (L - L₀) - d * (L - L₀ + (G - G₀))) :
    |W + (L₁ - L₀)| ≤ B + ρ * E ∧
      |W + (L₁ - L₀) + (G₁ - G₀)| ≤ B + E := by
  have t (a b : ℝ) (ha : 0 ≤ a) (hb : |b| ≤ B) : |a * b| ≤ a * B := by
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hb ha
  have hsum := abs_add_le (m * (L₁ - L₀)) ((q+d) * (L₁ - L))
  have hv := hsum.trans (add_le_add (t _ _ hm hl₀) (t _ _ (add_nonneg hq hd) hl))
  have hs' : d * E ≤ (m + q + d) * (ρ * E) := by
    linarith only [mul_le_mul_of_nonneg_right hs he,mul_nonneg hq (mul_nonneg hρ he)]
  constructor
  · rw [← mul_le_mul_iff_right₀ hpos,← abs_of_pos hpos,← abs_mul,abs_of_pos hpos]
    rw [show (m + q + d) * (W + (L₁ - L₀)) =
      m * (L₁ - L₀) + (q+d) * (L₁ - L) - d * (G - G₀) by linarith only [hw]]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hd]
    linarith only [hv,hs',mul_le_mul_of_nonneg_left hg hd]
  · rw [← mul_le_mul_iff_right₀ hpos,← abs_of_pos hpos,← abs_mul,abs_of_pos hpos]
    rw [show (m + q + d) * (W + (L₁ - L₀) + (G₁ - G₀)) =
      m * (L₁ - L₀) + (q+d) * (L₁ - L) + ((m+q) * (G₁ - G₀) + d * (G₁ - G)) by
        linarith only [hw]]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add hv (abs_add_le _ _))
    rw [abs_mul,abs_mul,abs_of_nonneg (add_nonneg hm hq),abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_left hg₁ (add_nonneg hm hq),
      mul_le_mul_of_nonneg_left hg₂ hd]


/-- The full system at a stationary value of the potential controls the
output errors reconstructed from the sensor concentrations at another state. -/
theorem sample_control (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x y z : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    (tx : envzCons x = ![E, R]) (ty : envzCons y = ![E, R]) (tz : envzCons z = ![E, R])
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hpos : 0 < m ∨ 0 < y 0) (hstat : l.W (Phase.velocity k m E R y) = 0)
    (B : ℝ) (s : ℝ) (ux : s ≤ l.L x ∧ l.L x ≤ s + B)
    (uy : s ≤ l.L y ∧ l.L y ≤ s + B) (uz : s ≤ l.L z ∧ l.L z ≤ s + B) :
    |l.W y - l.W x + (l.L z - l.L x)| ≤ B + ρ * E ∧
    |l.W y - l.W x + (l.L z - l.L x) + (boundPool z - boundPool x)| ≤ B + E := by
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  obtain ⟨xl,xu,xg,xg',_⟩ := l.range (hk 10).le hK x (fun i => (hx.1 i).le) tx
  obtain ⟨yl,yu,yg,yg',yp⟩ := l.range (hk 10).le hK y hy ty
  obtain ⟨zl,zu,zg,zg',_⟩ := l.range (hk 10).le hK z hz tz
  have er : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have ey : y 4 + y 5 + y 6 + y 7 = R := congrFun ty 1
  have he := potential_rate k m E R x hk hx l tx
  let q := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * y 0
  let d := l.rate * y 3 / x 4
  have hq := mul_pos (hk 8) (div_pos (add_pos_of_pos_of_nonneg (hk 10) l.nonneg)
    (add_pos (hk 9) (hk 10)))
  have hq' : 0 ≤ q := mul_nonneg hq.le (hy 0)
  have hd : 0 ≤ d := div_nonneg (mul_nonneg l.nonneg (hy 3)) (hx.1 4).le
  have hp : 0 < m + q + d := by
    apply add_pos_of_pos_of_nonneg _ hd
    rcases hpos with h | h
    · exact add_pos_of_pos_of_nonneg h hq'
    · exact add_pos_of_nonneg_of_pos hm (mul_pos hq h)
  have hshare : d ≤ ρ * (m + d) := by
    apply transfer_share m E R (x 6) (x 4) (y 3) l.rate ρ hm (hx.1 4) yp l.nonneg
      _ _ hρ hρ₀ hρ₁
    · rw [he]
      exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith only [xl]) hm
    · unfold boundPool at xg'
      linarith only [er,xg']
  have hb := potential_balance k m E R x y hk hx.1 l ty
  rw [hstat,he] at hb
  apply extremum m q d ρ E B _ (l.L y) (l.L x) (l.L z) (boundPool y) (boundPool x)
    (boundPool z) hm hq' hd hp hρ₀ hshare hE.le
  · rw [abs_le]
    constructor <;> linarith only [yl,uy,zl,uz]
  · rw [abs_le]
    constructor <;> linarith only [xl,ux,zl,uz]
  · rw [abs_le]; constructor <;> linarith only [yg,yg',xg,xg']
  · rw [abs_le]; constructor <;> linarith only [zg,zg',xg,xg']
  · rw [abs_le]; constructor <;> linarith only [zg,zg',yg,yg']
  · have hw : m * l.W y = m * l.W x - q * (y 6 - x 6) + d * (y 4 - x 4) := by
      simpa only [zero_add] using hb
    unfold Potential.W boundPool at *
    linarith only [hw,congrArg (fun b => d * b) er,congrArg (fun b => d * b) ey]

end LeanTheory.CRN.Design.Sensor
