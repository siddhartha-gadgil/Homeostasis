/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZColumn

/-! # A dilution-independent bound for the removal association input -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

variable {k : Chain} {s h : ℂ} {v : Fin 6 → ℂ} {w : Fin 6 → ℝ}

/-- The last return probability is in the disk of diameter [0,1].
The direction of its imaginary part is immaterial. -/
theorem return_disk {a z : ℂ} {b : ℝ} (hb : 0 < b) (hz : 0 ≤ z.re)
    (he : ((b : ℂ) + z) * a = b) :
    ‖a‖ ≤ 1 ∧ ‖1 - a‖ ^ 2 ≤ (1 - a).re := by
  have ht : ((b : ℂ) + z) * a * star a = b * star a := by rw [he]
  rw [mul_assoc,Complex.star_def,Complex.mul_conj] at ht
  have hr := congrArg Complex.re ht
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,zero_mul,mul_zero,sub_zero] at hr
  have ha : ‖a‖ ^ 2 ≤ a.re := by
    rw [Complex.sq_norm]
    apply le_of_mul_le_mul_left _ hb
    linarith only [hr,mul_nonneg hz (Complex.normSq_nonneg a)]
  refine ⟨by nlinarith [Complex.re_le_norm a],?_⟩
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im] at ha ⊢
  linarith only [ha]

/-- Absorb the real shift of the frequency into the load. -/
theorem shifted_load {D : ℂ} {K : ℝ} (hk : 0 < K) (hr : 0 ≤ s.re)
    (hi : 0 ≤ s.im) (hz : Sector D) (hd : ‖D‖ ^ 2 ≤ D.re) :
    (s.re + K) * ‖D‖ ≤ 1.011 * ‖s + K * D‖ := by
  have hsec : Sector ((s.re : ℂ) + K * D) := by
    have hh := hz.scale hk
    simp only [Sector,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_add]
    exact ⟨add_nonneg hr hh.1,by linarith only [hr,hh.2]⟩
  have hg := (sector_gain (s := s - s.re) (by simp) (by simpa using hi) hsec).2
  rw [show s - (s.re : ℂ) + (s.re + K * D) = s + K * D by ring] at hg
  have hb : ‖D‖ ^ 2 ≤ 1 := by nlinarith [Complex.re_le_norm D]
  have he : (s.re + K) * ‖D‖ ≤ ‖(s.re : ℂ) + K * D‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    have h₁ := mul_le_mul_of_nonneg_left hd (mul_nonneg hr hk.le)
    have h₂ := mul_le_mul_of_nonneg_left hb (sq_nonneg s.re)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      zero_add,add_zero] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  linarith only [hg,he]


/-- Elimination retaining the return coefficient at the last edge. -/
theorem edge_return (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hv : Rows k s v h 0) :
    ∃ a : ℂ, Sector (1 - a) ∧ ‖a‖ ≤ 1 ∧ ‖1 - a‖ ^ 2 ≤ (1 - a).re ∧
      (s + k.K * (1 - a)) * v 2 = h := by
  obtain ⟨p,hp,ep⟩ := eliminate hr hi k.hg le_rfl
    (show Disk 0 by norm_num [Disk])
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at ep
  obtain ⟨c,hc,ec⟩ := eliminate hr hi k.hJ k.hI.le hp
  obtain ⟨t,ht,et⟩ := branch hr hi k.hD k.hF hp hc
  obtain ⟨z,hz,ez⟩ := sector_step hr hi k.hB k.hC ht
  obtain ⟨a,ha,ea⟩ := sector_step hr hi k.hH k.hA hz
  have hs : 0 ≤ (s + k.A * (1 - z)).re := by
    rw [Complex.add_re]
    exact add_nonneg hr (hz.scale k.hA).1
  have he : ((k.H : ℂ) + (s + k.A * (1 - z))) * a = k.H := by linear_combination ea
  obtain ⟨h₁,h₂⟩ := return_disk k.hH hs he
  refine ⟨a,ha,h₁,h₂,?_⟩
  linear_combination
    z*a * hv.free + a * hv.adp + hv.removal + t*z*a * hv.atp +
    p*c*z*a * hv.phospho + c*z*a * hv.transfer - v 0*a * ez - v 1 * ea -
    v 3*z*a * et - v 4*c*z*a * ep - v 5*z*a * ec

/-- The four remaining states are driven only through ADP-bound EnvZ.
The removal-complex coordinate does not enter this maximum. -/
theorem outside_removal (hr : 0 ≤ s.re) (hw : Weights k s.re w) (hv : Rows k s v h 0)
    (T : ℝ) (ha : ‖v 1‖ ≤ T * w 1) :
    ∀ i, i ≠ 2 → ‖v i‖ ≤ T * w i := by
  let S := Finset.univ.erase (2 : Fin 6)
  have mem (i : Fin 6) (hi : i ≠ 2) : i ∈ S := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
  obtain ⟨j,hj',hj⟩ := Finset.exists_max_image S (fun i => ‖v i‖ / w i)
    ⟨1,mem 1 (by norm_num)⟩
  let M := ‖v j‖ / w j
  have hm : 0 ≤ M := div_nonneg (norm_nonneg _) (hw.pos _).le
  have le (i : Fin 6) (hi : i ≠ 2) : ‖v i‖ ≤ M * w i :=
    (div_le_iff₀ (hw.pos i)).mp (hj i (mem i hi))
  suffices M ≤ T from fun i h => (le i h).trans (mul_le_mul_of_nonneg_right this (hw.pos i).le)
  by_contra! hM
  have bound (i : Fin 6) (a : ℂ) : a.re * ‖v i‖ ≤ ‖a * v i‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg _)
  have mul (r : ℝ) (hr : 0 < r) (i : Fin 6) : ‖(r : ℂ) * v i‖ = r * ‖v i‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have free := (bound 0 (s + k.B + k.C)).trans (hv.free ▸ le_rfl :
    ‖(s + k.B + k.C) * v 0‖ ≤ ‖(k.A : ℂ) * v 1 + k.D * v 3 + k.J * v 5‖)
  have h₀ := free.trans ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl))
  rw [Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    mul _ k.hA,mul _ k.hD,mul _ k.hJ] at h₀
  have h₃ := bound 3 (s + k.D + k.F)
  rw [hv.atp,Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    mul _ k.hC] at h₃
  have h₅ := bound 5 (s + k.I + k.J)
  rw [hv.transfer,Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    mul _ k.hg] at h₅
  let P := fun i => ‖v i‖ < M * w i
  have h₁ : P 1 := ha.trans_lt (mul_lt_mul_of_pos_right hM (hw.pos _))
  have transfer (h' : P 4) : P 5 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (add_nonneg hr k.hI.le) k.hJ.le)
    linarith only [h₅,mul_lt_mul_of_pos_left h' k.hg,mul_le_mul_of_nonneg_left hw.transfer hm]
  have hz : P 0 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (add_nonneg hr k.hB.le) k.hC.le)
    have he := mul_le_mul_of_nonneg_left hw.free hm
    linarith only [h₀,he,mul_lt_mul_of_pos_left h₁ k.hA,
      mul_le_mul_of_nonneg_left (le 3 (by norm_num)) k.hD.le,
      mul_le_mul_of_nonneg_left (le 5 (by norm_num)) k.hJ.le]
  have ht' : P 3 := by
    apply lt_of_mul_lt_mul_left _ (add_nonneg (add_nonneg hr k.hD.le) k.hF.le)
    linarith only [h₃,mul_lt_mul_of_pos_left hz k.hC,mul_le_mul_of_nonneg_left hw.atp hm]
  have hph : P 4 := by
    have h₄ := bound 4 (s + k.g)
    rw [hv.phospho,add_zero] at h₄
    replace h₄ := h₄.trans (norm_add_le _ _)
    rw [Complex.add_re,Complex.ofReal_re,mul _ k.hF,mul _ k.hI] at h₄
    apply lt_of_mul_lt_mul_left _ (add_nonneg hr k.hg.le)
    linarith only [h₄,mul_lt_mul_of_pos_left ht' k.hF,mul_le_mul_of_nonneg_left hw.phospho hm,
      mul_le_mul_of_nonneg_left (le 5 (by norm_num)) k.hI.le]
  have hne := (Finset.mem_erase.mp hj').1
  have hall : P j := by
    fin_cases j
    · exact hz
    · exact h₁
    · exact (hne rfl).elim
    · exact ht'
    · exact hph
    · exact transfer hph
  exact hall.ne (div_mul_cancel₀ _ (hw.pos j).ne').symm

/-- The natural input is the relative association change, with flux
H times the reference ADP-bound concentration. The bound is independent
of the ratio of dilution to chemical exit. -/
theorem edge_column {u a : ℂ} (hr : 0 ≤ s.re) (hi : 0 ≤ s.im) (hs : s ≠ 0)
    (hw : Weights k s.re w) (hv : Rows k s v (s * (w 2 * u)) 0)
    (hu : (k.K : ℂ) * w 2 * u = k.H * w 1 * a) :
    ∀ i, ‖v i - (if i = 2 then (w i : ℂ) * u else 0)‖ ≤ 1.011 * ‖a‖ * w i := by
  obtain ⟨z,hz,hz₀,hz₁,he⟩ := edge_return hr hi hv
  let D := 1 - z
  let L := s + k.K * D
  have hg : ‖s‖ ≤ 1.011 * ‖L‖ := by
    have h := (sector_gain hr hi (hz.scale k.hK)).1
    unfold L D
    linarith only [h]
  have hL : 0 < ‖L‖ := by linarith only [hg,norm_pos_iff.mpr hs]
  have h₁ : ‖v 1‖ ≤ 1.011 * ‖a‖ * w 1 := by
    have eq : L * v 1 = s * z * (w 1 * a) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr k.hH.ne')
      unfold L D
      linear_combination (s + k.K) * he - (s + k.K * (1-z)) * hv.removal + s*z * hu
    apply le_of_mul_le_mul_left _ hL
    rw [← norm_mul,eq,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hw.pos 1)]
    have hb := (mul_le_of_le_one_right (norm_nonneg s) hz₀).trans hg
    linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (hw.pos 1).le (norm_nonneg a))]
  intro i
  split
  · subst i
    have eq : L * (v 2 - (w 2 : ℂ) * u) = -(D * (k.H * w 1 * a)) := by
      unfold L D
      linear_combination he - (1-z)*hu
    apply le_of_mul_le_mul_left _ hL
    rw [← norm_mul,eq,norm_neg,norm_mul,norm_mul,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos k.hH,abs_of_pos (hw.pos 1)]
    have hb : (s.re + k.K) * ‖D‖ ≤ 1.011 * ‖L‖ := shifted_load k.hK hr hi hz hz₁
    linarith only [mul_le_mul_of_nonneg_right hw.removal
        (mul_nonneg (norm_nonneg D) (norm_nonneg a)),
      mul_le_mul_of_nonneg_right hb (mul_nonneg (hw.pos 2).le (norm_nonneg a))]
  · rename_i h
    rw [sub_zero]
    exact outside_removal hr hw hv _ h₁ i h

end LeanTheory.CRN.Design.Sensor
