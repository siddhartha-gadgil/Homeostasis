/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZGrowth

/-! # The unique optimum under balanced growth -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth

variable {k : Fin 11 → ℝ} {m y z E I : ℝ}

theorem initial (hk : ∀ i, 0 < k i) (hm : 0 < m) : 0 < D k m 0 := by
  have := hk 0
  have := (coefficients hk hm).2.1
  simp only [D,mul_zero,add_zero]
  positivity

theorem segment (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hz : 0 < D k m z) (hy : y ∈ Set.Icc 0 z) : 0 < D k m y := by
  have h0 := initial hk hm
  obtain ⟨h1,h2⟩ := hy
  unfold D at *
  rcases le_total 0 (H k m*(m*J k m-g k m*(k 10+m))) with hl|hl
  · exact lt_of_lt_of_le h0 (add_le_add_right (mul_le_mul_of_nonneg_left h1 hl) _)
  · exact lt_of_lt_of_le hz (add_le_add_right (mul_le_mul_of_nonpos_left h2 hl) _)

theorem f_inc (hk : ∀ i, 0 < k i) (hm : 0 < m) (h : y < z)
    (hy : 0 < D k m y) (hz : 0 < D k m z) : f k m y < f k m z := by
  rw [f,f,div_lt_div_iff₀ hy hz]
  have h0 := initial hk hm
  have key : 0 < m * D k m 0 * (z-y) := by exact mul_pos (mul_pos hm h0) (sub_pos.mpr h)
  unfold D at *
  linarith only [key]

/-- Either reach the requested output or first reach the requested value of f. -/
theorem bracket (hk : ∀ i, 0 < k i) (hm : 0 < m) {M : ℝ} (hI : 0 < I)
    (hM : 0 < M) : ∃ z, 0 < z ∧ 0 < D k m z ∧ (I ≤ z ∨ M ≤ f k m z) := by
  by_cases h : 0 < D k m I
  · exact ⟨I,hI,h,.inl le_rfl⟩
  have hc : Continuous (fun x => m*x-M*D k m x) := by unfold D; fun_prop
  obtain ⟨z,⟨hz,_⟩,he⟩ := intermediate_value_Icc hI.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by
      simp only [mul_zero,zero_sub]; exact neg_nonpos.mpr (mul_pos hM (initial hk hm)).le,
      sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hM.le (le_of_not_gt h)).trans
        (mul_pos hm hI).le)⟩)
  change m*z-M*D k m z = 0 at he
  have hp : 0 < z := hz.lt_of_ne (by
    rintro rfl
    linarith [mul_pos hM (initial hk hm)])
  have hd : 0 < D k m z := pos_of_mul_pos_right
    (show 0 < M*D k m z by linarith [mul_pos hm hp]) hM.le
  exact ⟨z,hp,hd,.inr ((le_div_iff₀ hd).mpr (by linarith))⟩

theorem min_inc (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y) (h : y < z)
    (hz : 0 < D k m z) : minimum k m y < minimum k m z := by
  have hd := segment hk hm hz ⟨hy.le,h.le⟩
  have hf := f_inc hk hm h hd hz
  have hfy : 0 < f k m y := div_pos (mul_pos hm hy) hd
  have hfz := hfy.trans hf
  obtain ⟨hh,_,hg,hb,hn,_,_⟩ := coefficients hk hm
  have := hk 7
  have := hy.trans h
  have ha : ca k m y < ca k m z := by unfold ca; gcongr
  have hc : cb k m y < cb k m z := by unfold cb; gcongr
  have hcc : cc k m y < cc k m z := by unfold cc; gcongr
  obtain ⟨hay,hby,_⟩ := pos_coeff hk hm hy hd
  have := hby.trans hc
  unfold minimum
  gcongr

theorem min_exists (hk : ∀ i, 0 < k i) (hm : 0 < m) (hi : 0 < I) :
    ∃ y, 0 < y ∧ 0 < D k m y ∧ minimum k m y = I := by
  obtain ⟨hh,_,hg,hb,hn,_,_⟩ := coefficients hk hm
  have := hk 7
  obtain ⟨z,hz,hd,hend⟩ := bracket hk hm hi (show 0 < I/(n k m*b k m) by positivity)
  have hf : 0 < f k m z := div_pos (mul_pos hm hz) hd
  have ha : 0 < ca k m z := by unfold ca; positivity
  have upper : I ≤ minimum k m z := by
    unfold minimum cc
    rcases hend with h|h
    · exact le_trans h (by
        have : 0 < g k m*ca k m z := by positivity
        linarith [Real.sqrt_nonneg (ca k m z*cb k m z), show 0 < m*z/k 7 by positivity,
          show 0 < n k m*b k m*f k m z by positivity])
    · have ht := (div_le_iff₀ (by positivity)).mp h
      linarith [Real.sqrt_nonneg (ca k m z*cb k m z), show 0 < m*z/k 7 by positivity,
        mul_pos hg ha]
  have h0 : minimum k m 0 = 0 := by simp [minimum,cc,ca,f]
  have hc : ContinuousOn (minimum k m) (Set.Icc 0 z) := by
    have hf' : ContinuousOn (f k m) (Set.Icc 0 z) :=
      ContinuousOn.div (by fun_prop) (by unfold D; fun_prop) (fun _ hx => (segment hk hm hd hx).ne')
    unfold minimum cc ca cb
    fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hz.le hc ⟨by rw [h0]; exact hi.le,upper⟩
  exact ⟨y,hy.1.lt_of_ne (by rintro rfl; linarith),segment hk hm hd hy,he⟩


/-- At fixed total I there is a unique enzyme abundance at the highest output.
Every strictly lower positive output is attained at exactly two abundances. -/
theorem optimum (hk : ∀ i, 0 < k i) (hm : 0 < m) (hi : 0 < I) :
    ∃ y E, 0 < y ∧ 0 < E ∧ Achieves k m E I y ∧
      (∀ z F, Achieves k m F I z → z ≤ y) ∧
      (∀ F, Achieves k m F I y → F = E) ∧
      ∀ z, 0 < z → z < y →
        ∃ L R : ℝ, 0 < L ∧ L < R ∧ ∀ F, Achieves k m F I z ↔ F = L ∨ F = R := by
  obtain ⟨y,hy,hd,rfl⟩ := min_exists hk hm hi
  have ht := (threshold hk hm hy hd).2
  refine ⟨y,enzyme k m y (best k m y),hy,?_,(ht _).mpr rfl,?_,fun F => (ht F).mp,?_⟩
  · obtain ⟨_,_,hg,_,_,hu,hv⟩ := coefficients hk hm
    have := hk 7
    have := (pos_coeff hk hm hy hd).2.2
    have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
    unfold enzyme adp
    positivity
  · intro z F h
    obtain ⟨hz,hz',_⟩ := (achieves_iff hk hm).mp h
    exact le_of_not_gt fun hlt => (min_inc hk hm hy hlt hz').not_ge
      ((threshold hk hm hz hz').1 _ _ h)
  · intro z hz hlt
    exact two_abundances hk hm hz (segment hk hm hd ⟨hz.le,hlt.le⟩) (min_inc hk hm hz hlt hd)


def base (k : Fin 11 → ℝ) (m y : ℝ) :=
  (U k m+V k m*y)*f k m y*g k m+m*y/k 7
def weight (k : Fin 11 → ℝ) (m y : ℝ) :=
  y+(U k m+V k m*y)*f k m y

theorem enzyme_split (k : Fin 11 → ℝ) (m y s : ℝ) :
    enzyme k m y s = base k m y + weight k m y/s := by
  unfold enzyme adp base weight
  simp only [div_eq_mul_inv]
  ring

theorem base_inc (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y) (h : y < z)
    (hz : 0 < D k m z) : base k m y < base k m z ∧ weight k m y < weight k m z := by
  have hd := segment hk hm hz ⟨hy.le,h.le⟩
  have hf := f_inc hk hm h hd hz
  have hfy : 0 < f k m y := div_pos (mul_pos hm hy) hd
  have hfz := hfy.trans hf
  obtain ⟨_,_,hg,_,_,hu,hv⟩ := coefficients hk hm
  have := hk 7
  have := hy.trans h
  unfold base weight
  constructor <;> gcongr

theorem base_exists (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) :
    ∃ y, 0 < y ∧ 0 < D k m y ∧ base k m y = E := by
  obtain ⟨_,_,hg,_,_,hu,hv⟩ := coefficients hk hm
  have h7 := hk 7
  obtain ⟨z,hz,hd,hend⟩ := bracket hk hm (show 0 < E*k 7/m by positivity)
    (show 0 < E/(U k m*g k m) by positivity)
  have hf : 0 < f k m z := div_pos (mul_pos hm hz) hd
  have upper : E ≤ base k m z := by
    unfold base
    rcases hend with h|h
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ h7]
      linarith [(div_le_iff₀ hm).mp h]
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have ht := (div_le_iff₀ (by positivity)).mp h
      linarith [show 0 < V k m*z*f k m z*g k m by positivity]
  have h0 : base k m 0 = 0 := by simp [base,f]
  have hc : ContinuousOn (base k m) (Set.Icc 0 z) := by
    have hf' : ContinuousOn (f k m) (Set.Icc 0 z) :=
      ContinuousOn.div (by fun_prop) (by unfold D; fun_prop) (fun _ hx => (segment hk hm hd hx).ne')
    unfold base
    fun_prop
  obtain ⟨y,hy,eq⟩ := intermediate_value_Icc hz.le hc ⟨by rw [h0]; exact he.le,upper⟩
  exact ⟨y,hy.1.lt_of_ne (by rintro rfl; linarith),segment hk hm hd hy,eq⟩

/-- At fixed E the product a y has no pole at the endpoint base = E. -/
def boundADP (k : Fin 11 → ℝ) (m E y : ℝ) :=
  m*y*(E+y)/(D k m y+m*(U k m+V k m*y))

theorem product_identity (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y)
    (hd : 0 < D k m y) {s : ℝ} (he : E = enzyme k m y s) :
    adp k m y s*y = boundADP k m E y := by
  obtain ⟨_,_,_,_,_,hu,hv⟩ := coefficients hk hm
  have := hk 7
  rw [boundADP, eq_div_iff (by positivity),he,enzyme]
  have h : adp k m y s*y*D k m y = m*y*(y/s+g k m*y) := by
    unfold adp f
    rw [show m*y/D k m y*(1/s+g k m)*y*D k m y =
        m*y/D k m y*D k m y*((1/s+g k m)*y) by ring, div_mul_cancel₀ _ hd.ne']
    ring
  rw [g] at h
  linear_combination h

def rest (k : Fin 11 → ℝ) (m E y : ℝ) :=
  y+m*y/k 7+(H k m+b k m)*boundADP k m E y+n k m*b k m*f k m y

theorem regulator_split (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y)
    (hd : 0 < D k m y) {s : ℝ} (he : E = enzyme k m y s) :
    regulator k m y s = rest k m E y + cb k m y*s := by
  unfold rest regulator cost cc ca
  rw [← product_identity hk hm hy hd he]
  unfold adp
  simp only [div_eq_mul_inv]
  ring

theorem equilibrium_exists (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hi : 0 < I) :
    ∃ x, PositiveSteady k m E I x := by
  obtain ⟨z,hz,hd,eq⟩ := base_exists hk hm he
  obtain ⟨_,_,_,_,_,hu,hv⟩ := coefficients hk hm
  let F := fun y => (rest k m E y-I)*(E-base k m y)+cb k m y*weight k m y
  have hc : ContinuousOn F (Set.Icc 0 z) := by
    have hf' : ContinuousOn (f k m) (Set.Icc 0 z) :=
      ContinuousOn.div (by fun_prop) (by unfold D; fun_prop) (fun _ hx => (segment hk hm hd hx).ne')
    have hw : ContinuousOn (boundADP k m E) (Set.Icc 0 z) := by
      unfold boundADP
      apply ContinuousOn.div (by fun_prop) (by unfold D; fun_prop)
      intro x hx
      have := segment hk hm hd hx
      have := hx.1
      positivity
    unfold F rest base cb weight
    fun_prop
  have h0 : F 0 < 0 := by
    simpa [F,rest,base,weight,boundADP,f] using mul_neg_of_neg_of_pos (neg_neg_of_pos hi) he
  have h1 : 0 < F z := by
    have := (pos_coeff hk hm hz hd).2.1
    have hf : 0 < f k m z := div_pos (mul_pos hm hz) hd
    simp only [F,eq,sub_self,mul_zero,zero_add,weight]
    positivity
  obtain ⟨y,⟨hl,hr⟩,h⟩ := intermediate_value_Icc hz.le hc ⟨h0.le,h1.le⟩
  have hy := hl.lt_of_ne (by rintro rfl; linarith)
  have hyz := hr.lt_of_ne (by rintro rfl; linarith)
  have hdy := segment hk hm hd ⟨hl,hr⟩
  have hw : 0 < weight k m y := by
    have hf : 0 < f k m y := div_pos (mul_pos hm hy) hdy
    unfold weight
    positivity
  have gap : 0 < E-base k m y := sub_pos.mpr ((base_inc hk hm hy hyz hd).1.trans_eq eq)
  let s := weight k m y/(E-base k m y)
  have hs : 0 < s := div_pos hw gap
  have he' : E = enzyme k m y s := by
    rw [enzyme_split,show weight k m y/s = E-base k m y by unfold s; field_simp]
    ring
  refine ⟨_,(totals hk hm hy hs hdy).mpr ⟨he',?_⟩⟩
  rw [regulator_split hk hm hy hdy he']
  unfold F at h
  unfold s
  field_simp
  linarith


theorem rest_inc (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hy : 0 < y) (h : y < z) (hz : 0 < D k m z) :
    rest k m E y < rest k m E z ∧ cb k m y < cb k m z := by
  obtain ⟨hh,_,hg,hb,hn,hu,hv⟩ := coefficients hk hm
  have := hk 7
  have hp := hy.trans h
  have hd := segment hk hm hz ⟨hy.le,h.le⟩
  have hf := f_inc hk hm h hd hz
  have hw : boundADP k m E y < boundADP k m E z := by
    have aux : m*y/(D k m y+m*(U k m+V k m*y)) <
        m*z/(D k m z+m*(U k m+V k m*z)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have key : 0 < m*(D k m 0+m*U k m)*(z-y) :=
        mul_pos (mul_pos hm (add_pos (initial hk hm) (mul_pos hm hu))) (sub_pos.mpr h)
      unfold D at *
      linarith only [key]
    unfold boundADP
    rw [mul_div_right_comm, mul_div_right_comm (m*z)]
    gcongr
  unfold rest cb
  constructor <;> gcongr

theorem output_inc (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hy : 0 < y) (h : y < z) (hz : 0 < D k m z)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ey : E = enzyme k m y s) (ez : E = enzyme k m z t) :
    regulator k m y s < regulator k m z t := by
  have hd := segment hk hm hz ⟨hy.le,h.le⟩
  obtain ⟨hr,hb⟩ := rest_inc hk hm he hy h hz
  obtain ⟨h1,h2⟩ := base_inc hk hm hy h hz
  have := (pos_coeff hk hm hy hd).2.1
  have := hy.trans h
  have := (pos_coeff hk hm (hy.trans h) hz).2.1
  have hst : s < t := by
    by_contra! hle
    have hw : 0 < weight k m y := by
      obtain ⟨_,_,_,_,_,hu,hv⟩ := coefficients hk hm
      have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
      unfold weight
      positivity
    rw [enzyme_split] at ey ez
    have aux := (div_le_div_of_nonneg_left hw.le ht hle).trans_lt
      ((div_lt_div_iff_of_pos_right ht).mpr h2)
    linarith
  rw [regulator_split hk hm hy hd ey, regulator_split hk hm (hy.trans h) hz ez]
  gcongr

theorem unique_equilibrium (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hi : 0 < I) :
    ∃! x, PositiveSteady k m E I x := by
  obtain ⟨x,hx⟩ := equilibrium_exists hk hm he hi
  refine ⟨x,hx,?_⟩
  intro w hw
  obtain ⟨dx,ex⟩ := covers hk hm hx
  obtain ⟨dw,ew⟩ := covers hk hm hw
  have px := hx.1 6
  have pw := hw.1 6
  have sx := div_pos px (hx.1 3)
  have sw := div_pos pw (hw.1 3)
  obtain ⟨xe,xi⟩ := (totals hk hm px sx dx).mp ((congrArg (PositiveSteady k m E I) ex).mp hx)
  obtain ⟨we,wi⟩ := (totals hk hm pw sw dw).mp ((congrArg (PositiveSteady k m E I) ew).mp hw)
  have equal : w 6 = x 6 := by
    rcases lt_trichotomy (w 6) (x 6) with h|h|h
    · exact False.elim ((output_inc hk hm he pw h dx sw sx we xe).ne (wi.symm.trans xi))
    · exact h
    · exact False.elim ((output_inc hk hm he px h dw sx sw xe we).ne (xi.symm.trans wi))
  rw [equal] at we ew sw
  have ratio : x 6/w 3 = x 6/x 3 := by
    rcases lt_trichotomy (x 6/w 3) (x 6/x 3) with h|h|h
    · exact False.elim ((enzyme_anti hk hm px dx sw h).ne (xe.symm.trans we))
    · exact h
    · exact False.elim ((enzyme_anti hk hm px dx sx h).ne (we.symm.trans xe))
  rw [ratio] at ew
  exact ew.trans ex.symm

end LeanTheory.CRN.Design.Growth
