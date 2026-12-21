/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensorInputs

/-! # The sensor potential and its coefficient bounds -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Productive ATP capture relative to ADP binding. -/
def competition (k : Chain) : ℝ := k.C * k.F / (k.B * (k.D + k.F))

/-- Coefficients of the potential, normalized to vanish on free EnvZ.
The removal-complex coefficient is a + (O + rate) / K. -/
structure Potential (k : Chain) (O : ℝ) where
  rate : ℝ
  a : ℝ
  t : ℝ
  p : ℝ
  c : ℝ
  free : k.B * a + k.C * t = -rate
  adp : k.A * a = rate + k.H * ((O + rate) / k.K)
  atp : (k.D + k.F) * t = rate + k.F * p
  transfer : k.g * (p - c) = rate
  exit : k.J * (c + 1) = rate + k.I * (p - c)
  nonneg : 0 ≤ rate

/-- Solve the Poisson equations by interpolating between zero flux
and an increasing affine correction. -/
theorem potential_exists (k : Chain) (O : ℝ)
    (h : k.H * (O / k.K) ≤ k.A * competition k) :
    Nonempty (Potential k O) := by
  have hA := k.hA
  have hB := k.hB
  have hC := k.hC
  have hD := k.hD
  have hF := k.hF
  have hK := k.hK
  have hg := k.hg
  have hI := k.hI
  have hJ := k.hJ
  have hH := k.hH
  let A := (1 + k.H / k.K) / k.A
  let C := (1 + k.I / k.g) / k.J
  let P := C + 1 / k.g
  let T := (1 + k.F * P) / (k.D + k.F)
  let a := k.H * (O / k.K) / k.A
  let t := k.F / (k.D + k.F)
  have hden : 0 < 1 + k.B * A + k.C * T := by unfold A T P C; positivity
  have hnum : 0 ≤ k.C * t - k.B * a := by
    have ha : a ≤ competition k := (div_le_iff₀ hA).mpr (by linarith)
    have ht : k.B * competition k = k.C * t := by
      unfold competition t
      field_simp
    linarith only [ht,mul_le_mul_of_nonneg_left ha hB.le]
  let r := (k.C * t - k.B * a) / (1 + k.B * A + k.C * T)
  refine ⟨⟨r,a+r*A,-t+r*T,-1+r*P,-1+r*C,?_,?_,?_,?_,?_,div_nonneg hnum hden.le⟩⟩
  · have he : r * (1 + k.B * A + k.C * T) = k.C * t - k.B * a :=
      div_mul_cancel₀ _ hden.ne'
    linarith only [he]
  · unfold a A
    field_simp
    ring
  · unfold t T
    field_simp
    ring
  · unfold P
    field_simp
    ring
  · unfold P C
    field_simp
    ring

/-- Uniform intervals for the four independent potential coefficients. -/
theorem Potential.bounds {k : Chain} {O : ℝ} (l : Potential k O) (ho : 0 ≤ O) :
    0 ≤ l.a ∧ l.a ≤ competition k ∧ -1 ≤ l.c ∧ l.c ≤ l.p ∧ l.p ≤ 0 ∧
      -1 ≤ l.t ∧ l.t ≤ 0 := by
  have hA := k.hA
  have hB := k.hB
  have hC := k.hC
  have hF := k.hF
  have hD := k.hD
  have hn := l.nonneg
  have ha : 0 ≤ l.a := nonneg_of_mul_nonneg_right (l.adp.ge.trans'
    (add_nonneg hn (mul_nonneg k.hH.le (div_nonneg (add_nonneg ho hn) k.hK.le)))) hA
  have ht : l.t ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [l.free,hn,mul_nonneg hB.le ha]) hC
  have hp : l.p ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [l.atp,hn,mul_nonpos_of_nonneg_of_nonpos (add_pos hD hF).le ht]) hF
  have hpc : 0 ≤ l.p - l.c := nonneg_of_mul_nonneg_right
    (l.transfer.ge.trans' hn) k.hg
  have hc : -1 ≤ l.c := by
    have := nonneg_of_mul_nonneg_right (l.exit.ge.trans'
      (add_nonneg hn (mul_nonneg k.hI.le hpc))) k.hJ
    linarith
  have ht' : -k.F ≤ (k.D + k.F) * l.t := by
    linarith only [l.atp,hn,mul_nonneg hF.le (show 0 ≤ l.p + 1 by linarith)]
  refine ⟨ha,?_,hc,sub_nonneg.mp hpc,hp,?_,ht⟩
  · unfold competition
    rw [le_div_iff₀ (by positivity)]
    linarith only [congrArg (fun z => (k.D + k.F) * z) l.free,
      mul_nonneg (add_pos hD hF).le hn,mul_le_mul_of_nonneg_left ht' hC.le]
  · apply le_of_mul_le_mul_left _ (add_pos hD hF)
    linarith


/-- The positive equilibrium supplies the sign condition when free
OmpR-P is at least the competition ratio times the ADP-side pool. -/
theorem occupied_potential (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hy : competition (freeze k x hk hx.1) * (x 0 + x 7) ≤ x 6) :
    Nonempty (Potential (freeze k x hk hx.1) (k 10)) := by
  let q := freeze k x hk hx.1
  have eq := hx.2
  unfold Growth.Steady at eq
  rw [envz_field] at eq
  have h₀ := eq 0
  have h₂ := eq 2
  have h₃ := eq 3
  have h₅ := eq 5
  have h₆ := eq 6
  have h₇ := eq 7
  norm_num at h₀ h₂ h₃ h₅ h₆ h₇
  have hprod : (k 4 * x 2) * (k 3 + k 4) ≤ k 2 * k 4 * x 1 := by
    linarith only [congrArg (fun z => k 4 * z) h₂,
      mul_nonneg (hk 4).le (mul_nonneg hm (hx.1 2).le)]
  have hflux : k 4 * x 2 ≤ competition q * (k 1 * x 1) := by
    change _ ≤ k 2 * k 4 / (k 1 * (k 3 + k 4)) * _
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))]
    linarith only [mul_le_mul_of_nonneg_left hprod (hk 1).le]
  have hcat : k 10 * x 7 + m * (x 7 + x 6) ≤ k 4 * x 2 := by
    linarith only [h₃,h₅,h₆,h₇,mul_nonneg hm (hx.1 3).le,mul_nonneg hm (hx.1 5).le]
  have hrel : k 1 * x 1 = k 0 * x 0 + m * (x 0 + x 7) := by linarith only [h₀,h₇]
  have hrem : (k 10 + m) * x 7 ≤ k 0 * competition q * x 0 := by
    rw [hrel] at hflux
    linarith only [hcat,hflux,mul_le_mul_of_nonneg_left hy hm]
  apply potential_exists
  apply le_of_mul_le_mul_right _ (hx.1 0)
  change k 8 * x 6 * (k 10 / (k 9 + k 10)) * x 0 ≤ k 0 * competition q * x 0
  apply le_trans _ hrem
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (add_pos (hk 9) (hk 10))]
  linarith only [congrArg (fun z => k 10 * z) h₇,
    mul_nonneg (hk 9).le (mul_nonneg hm (hx.1 7).le)]


/-- The positive equilibrium supplies the sign condition when free
OmpR-P is at least the competition ratio times the sensor total. -/
theorem equilibrium_potential (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (ht : envzCons x = ![E, R])
    (hy : competition (freeze k x hk hx.1) * E ≤ x 6) :
    Nonempty (Potential (freeze k x hk hx.1) (k 10)) := by
  let q := freeze k x hk hx.1
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
  have hα : 0 < competition q := div_pos (mul_pos q.hC q.hF)
    (mul_pos q.hB (add_pos q.hD q.hF))
  apply occupied_potential k m E R x hk hm hx
  exact (mul_le_mul_of_nonneg_left (show x 0 + x 7 ≤ E by
    linarith [hx.1 1,hx.1 2,hx.1 3,hx.1 5]) hα.le).trans hy

variable {q : Chain} {O : ℝ}

/-- Auxiliary sensor form, with the removal complex subtracted. -/
def Potential.L (l : Potential q O) (y : Fin 8 → ℝ) : ℝ :=
  l.a * y 0 + (l.a + (O + l.rate) / q.K - 1) * y 7 +
    l.t * y 2 + l.p * y 3 + l.c * y 5

/-- Complementary form for the unphosphorylated regulator balance. -/
def Potential.M (l : Potential q O) (y : Fin 8 → ℝ) : ℝ :=
  l.L y + y 5 + y 7

/-- Compensated free output. -/
def Potential.W (l : Potential q O) (y : Fin 8 → ℝ) : ℝ :=
  y 6 - l.L y

/-- Exact compensated output balance at any point of the sensor class.
Only the two substrate deviations remain in the nonlinear terms. -/
theorem potential_balance (k : Fin 11 → ℝ) (m E R : ℝ) (x y : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hx : ∀ i, 0 < x i) (l : Potential (freeze k x hk hx) (k 10))
    (ht : envzCons y = ![E, R]) :
    l.W (Phase.velocity k m E R y) + m * l.W y =
      l.rate * E - k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * y 0 * (y 6 - x 6) +
        l.rate * y 3 / x 4 * (y 4 - x 4) := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hz := l.free
  have ha := l.adp
  have ht' := l.atp
  have hp := l.transfer
  have hc := l.exit
  simp only [freeze] at hz ha ht' hp hc
  have hg : l.rate * y 3 / x 4 = k 5 * (l.p - l.c) * y 3 := by
    rw [div_eq_iff (hx 4).ne']
    linear_combination -y 3 * hp
  have hd := div_mul_cancel₀ (k 10 + l.rate) (add_pos (hk 9) (hk 10)).ne'
  rw [hg]
  simp only [Potential.W,Potential.L,Phase.velocity,envz_field,freeze,Matrix.cons_val_zero,
    Matrix.cons_val,Fin.isValue]
  linear_combination l.rate * he - y 1 * hz + y 0 * ha + y 2 * ht' + y 7 * hd + y 5 * hc +
    y 3 * hp

/-- At equilibrium the potential flux equals dilution of the compensated output. -/
theorem potential_rate (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hx : Growth.PositiveSteady k m E R x)
    (l : Potential (freeze k x hk hx.1) (k 10)) (ht : envzCons x = ![E, R]) :
    l.rate * E = m * l.W x := by
  have h := potential_balance k m E R x x hk hx.1 l ht
  have hv : Phase.velocity k m E R x = 0 := funext hx.2
  rw [hv,show l.W 0 = 0 by simp [Potential.W,Potential.L]] at h
  simpa using h.symm

end LeanTheory.CRN.Design.Sensor
