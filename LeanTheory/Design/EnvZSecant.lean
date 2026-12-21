/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFlow

/-! # Recover grouped EnvZ concentrations from the pool and its four reaction rows

The difference of two bilinear transfer fluxes is linear in the state differences
with one free concentration taken from each state. Its sign pattern implies
injectivity for every nonnegative growth rate.
-/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Phase

open scoped Topology

/-- The five differences in free EnvZ, ATP-bound EnvZ, p+c, c and y+h. -/
abbrev Pools := ℝ × ℝ × ℝ × ℝ × ℝ

/-- Conditions on the mixed coefficients of the difference equations.
The free phospho-EnvZ coefficient v must be positive. The free OmpR
coefficient g may vanish. -/
def admissible (p : Rates) : Prop :=
  0 < p 0 ∧ 0 ≤ p 1 ∧ 0 < p 2 ∧ 0 ≤ p 3 ∧ 0 < p 4 ∧ 0 ≤ p 5 ∧
  0 < p 6 ∧ 0 ≤ p 8 ∧ 0 ≤ p 9 ∧ 0 ≤ p 10

/-- The first output is the difference of X = a+h at equal EnvZ totals.
The remaining four are differences of the velocities of t, p+c, c and V. -/
def readout (p : Rates) (s : Pools) : Pools :=
  let (z, t, w, c, u) := s
  let x := -(z + t + w)
  (x, p 0 * z - (p 1 + p 2 + p 10) * t,
    p 2 * t - p 6 * c - p 10 * w,
    p 3 * (w - c) - p 4 * (u + c) - (p 5 + p 6 + p 10) * c,
    p 6 * c - p 7 * x + p 8 * p 9 * z - p 10 * (u + p 8 * x))

/-- Homogeneity of the readout in the concentration differences. -/
theorem readout_smul (p : Rates) (a : ℝ) (s : Pools) :
    readout p (a • s) = a • readout p s := by
  simp only [readout, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.ext_iff]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- A positive free EnvZ difference forces a positive complex difference
and a negative output difference, contradicting the last equation. -/
theorem readout_nonpos (p : Rates) (hp : admissible p) (s : Pools) (h : readout p s = 0) :
    s.1 ≤ 0 := by
  obtain ⟨C, D, F, g, v, U, J, r, B, m⟩ := hp
  obtain ⟨z, t, w, c, u⟩ := s
  simp only [readout, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨hx, ht, hw, hc, hu⟩ := h
  rw [hx, mul_zero, sub_zero, mul_zero, add_zero] at hu
  change z ≤ 0
  by_contra! hz
  have ht' : 0 < t := pos_of_mul_pos_right
    (show 0 < (p 1 + p 2 + p 10) * t by rw [← sub_eq_zero.mp ht]; positivity) (by positivity)
  have hw' : w < 0 := by linarith only [hx, hz, ht']
  have hc' : 0 < c := pos_of_mul_pos_right (show 0 < p 6 * c by
    linarith only [hw, mul_pos F ht', mul_nonpos_of_nonneg_of_nonpos m hw'.le]) J.le
  have hu' : u < 0 := by
    apply neg_of_mul_neg_right _ v.le
    linarith only [hc, mul_nonpos_of_nonneg_of_nonpos g (sub_nonpos.mpr (hw'.trans hc').le),
      mul_pos v hc', mul_nonneg (show 0 ≤ p 5 + p 6 + p 10 by positivity) hc'.le]
  linarith only [hu, mul_pos J hc', mul_nonneg (mul_nonneg r B) hz.le,
    mul_nonpos_of_nonneg_of_nonpos m hu'.le]

/-- No nonzero difference can be invisible, including at zero growth and zero capture. -/
theorem readout_kernel (p : Rates) (hp : admissible p) (s : Pools) (h : readout p s = 0) :
    s = 0 := by
  have h₁ := readout_nonpos p hp s h
  have h₂ := readout_nonpos p hp ((-1 : ℝ) • s) (by rw [readout_smul, h, smul_zero])
  obtain ⟨z, t, w, c, u⟩ := s
  have hz : z = 0 := le_antisymm h₁ (by simpa using h₂)
  obtain ⟨C, D, F, g, v, U, J, r, B, m⟩ := hp
  subst z
  simp only [readout, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_zero,
    zero_sub, neg_eq_zero, zero_add] at h
  obtain ⟨hx, ht, hw, hc, _⟩ := h
  have ht' := (mul_eq_zero.mp ht).resolve_left (show p 1 + p 2 + p 10 ≠ 0 by positivity)
  subst t
  simp only [zero_add] at hx
  subst w
  simp only [mul_zero, sub_zero, zero_sub, neg_eq_zero] at hw
  have hc' := (mul_eq_zero.mp hw).resolve_left J.ne'
  subst c
  simp only [sub_zero, add_zero, mul_zero, zero_sub, neg_eq_zero] at hc
  have hu := (mul_eq_zero.mp hc).resolve_left v.ne'
  subst u
  rfl


/-- The inverse bound holds with one constant on a neighborhood of every
nonempty compact set of admissible coefficients. -/
theorem readout_uniform {K : Set Rates} (hK : IsCompact K) (hne : K.Nonempty)
    (hp : ∀ p ∈ K, admissible p) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ s, ‖s‖ ≤ L * ‖readout q s‖ := by
  let S := Metric.sphere (0 : Pools) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hn : S.Nonempty := ⟨(1, 0, 0, 0, 0), by simp [S, Prod.norm_def]⟩
  have hc : Continuous (fun y : Rates × Pools => ‖readout y.1 y.2‖) := by
    unfold readout
    fun_prop
  obtain ⟨⟨p₀, s₀⟩, ⟨hp₀, hs₀⟩, hmin⟩ :=
    (hK.prod hs).exists_isMinOn (hne.prod hn) hc.continuousOn
  let δ := ‖readout p₀ s₀‖ / 2
  have hd : 0 < δ := by
    apply half_pos
    apply norm_pos_iff.mpr
    intro he
    have hh := readout_kernel p₀ (hp p₀ hp₀) s₀ he
    simp [S, hh] at hs₀
  refine ⟨δ⁻¹, by positivity, fun p hpk => ?_⟩
  have h : ∀ᶠ q in 𝓝 p, ∀ s ∈ S, δ < ‖readout q s‖ := by
    apply hs.eventually_forall_of_forall_eventually
    intro s hss
    apply (isOpen_lt continuous_const hc).mem_nhds
    have hh : ‖readout p₀ s₀‖ ≤ ‖readout p s‖ := hmin (show (p, s) ∈ K ×ˢ S from ⟨hpk, hss⟩)
    change δ < ‖readout p s‖
    unfold δ at *
    linarith
  filter_upwards [h] with q hq s
  by_cases hz : s = 0
  · rw [hz, norm_zero]
    positivity
  have hz' := norm_pos_iff.mpr hz
  have hh := hq (‖s‖⁻¹ • s) (by simp [S, norm_smul, inv_mul_cancel₀ hz'.ne'])
  rw [readout_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
    lt_div_iff₀ hz'] at hh
  rw [inv_mul_eq_div, le_div_iff₀ hd, mul_comm]
  exact hh.le

/-- Concentration pools at an eight-species state. -/
def pools (y : Fin 8 → ℝ) : Pools := (y 1, y 2, y 3 + y 5, y 5, y 6 + y 7)

/-- Use free OmpR from the first state and free phospho-EnvZ from the second.
This gives an exact difference formula for the mass-action product. -/
def mixed (k : Fin 11 → ℝ) (m : ℝ) (y z : Fin 8 → ℝ) : Rates :=
  ![k 2, k 3, k 4, k 5 * y 4, k 5 * z 3, k 6, k 7, k 10, k 10 / k 0, k 1, m]

/-- Pool X together with the rates of change of t, p+c, c and V. -/
def observed (k : Fin 11 → ℝ) (m E R : ℝ) (y : Fin 8 → ℝ) : Pools :=
  let v := group (k 10 / k 0) (velocity k m E R y)
  (y 0 + y 7, v 1, v 2, v 3, v 4)

/-- Exact difference identity on the prescribed totals. -/
theorem secant (k : Fin 11 → ℝ) (m E R : ℝ) (y z : Fin 8 → ℝ)
    (ha : k 0 ≠ 0) (hy : envzCons y = ![E, R]) (hz : envzCons z = ![E, R]) :
    readout (mixed k m y z) (pools y - pools z) =
      observed k m E R y - observed k m E R z := by
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun hy 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun hy 1
  have he' : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun hz 0
  have hr' : z 4 + z 5 + z 6 + z 7 = R := congrFun hz 1
  have hx : -(y 1 - z 1 + (y 2 - z 2) + (y 3 + y 5 - (z 3 + z 5))) =
      y 0 + y 7 - (z 0 + z 7) := by linarith
  have hrr : z 4 = y 4 + (y 6 + y 7 - (z 6 + z 7) + (y 5 - z 5)) := by linarith
  simp only [observed, grouped_velocity, signals, readout, mixed, pools, Prod.fst_sub,
    Prod.snd_sub, Prod.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, hx, hrr]
  refine ⟨trivial, by ring, by ring, by ring, ?_⟩
  field_simp
  ring


/-- Splicing one coefficient preserves proximity to a common reference vector. -/
theorem mixed_near (p : Rates) {U : Set Rates} (hu : U ∈ 𝓝 p) :
    ∃ N ∈ 𝓝 p, ∀ (k : Fin 11 → ℝ) (m : ℝ) (y z : Fin 8 → ℝ),
      coefficients k m y ∈ N → coefficients k m z ∈ N → mixed k m y z ∈ U := by
  let f : Rates × Rates → Rates := fun q i => if i = 4 then q.2 i else q.1 i
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases h : i = 4
    · simp only [f, ite_eq_left h]
      fun_prop
    · simp only [f, ite_eq_right h]
      fun_prop
  have he : f (p, p) = p := by ext; simp [f]
  have hh : f ⁻¹' U ∈ 𝓝 (p, p) := hf.continuousAt.preimage_mem_nhds (by rwa [he])
  rw [nhds_prod_eq] at hh
  obtain ⟨S, hs, T, ht, hst⟩ := Filter.mem_prod_iff.mp hh
  refine ⟨S ∩ T, Filter.inter_mem hs ht, fun k m y z hy hz => ?_⟩
  have h := hst (show (coefficients k m y, coefficients k m z) ∈ S ×ˢ T from ⟨hy.1, hz.2⟩)
  have eq : f (coefficients k m y, coefficients k m z) = mixed k m y z := by
    funext i
    fin_cases i <;> rfl
  exact eq ▸ (show f (coefficients k m y, coefficients k m z) ∈ U from h)

/-- Uniform reconstruction of concentration differences from differences of
the ADP pool and the four measured velocities. No stationarity is required. -/
theorem secant_uniform {K : Set Rates} (hK : IsCompact K) (hne : K.Nonempty)
    (hp : ∀ p ∈ K, admissible p) :
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ K, ∃ N ∈ 𝓝 p,
    ∀ (k : Fin 11 → ℝ) (m E R : ℝ) (y z : Fin 8 → ℝ),
      k 0 ≠ 0 → envzCons y = ![E, R] → envzCons z = ![E, R] →
      coefficients k m y ∈ N → coefficients k m z ∈ N →
      ‖pools y - pools z‖ ≤ L * ‖observed k m E R y - observed k m E R z‖ := by
  obtain ⟨L, hL, h⟩ := readout_uniform hK hne hp
  refine ⟨L, hL, fun p hpk => ?_⟩
  obtain ⟨N, hn, hm⟩ := mixed_near p (h p hpk)
  refine ⟨N, hn, fun k m E R y z ha hy hz hcy hcz => ?_⟩
  rw [← secant k m E R y z ha hy hz]
  exact hm k m y z hcy hcz _

end LeanTheory.CRN.Design.Phase
