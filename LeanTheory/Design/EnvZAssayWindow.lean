/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZComparisons
public import LeanTheory.Design.EnvZScarceSensor

/-! # Finite observations and global stability -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Assay

open Phase Sensor Set Filter
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R f u : ℝ} {x : State}

/-- A finite observation in the closed model. E and R are the totals in
this observation and may differ from those of the growing population. -/
structure Window (k : Fin 11 → ℝ) (E R u : ℝ) (y : ℝ → State) : Prop where
  time : 0 < u
  ne : ∀ t ∈ Icc 0 u, 0 ≤ y t
  totals : ∀ t ∈ Icc 0 u, envzCons (y t) = ![E, R]
  path : ∀ t ∈ Icc 0 u, HasDerivAt y (velocity k 0 E R (y t)) t

variable {y : ℝ → State}

/-- The closed sensor-only balance includes an unknown fraction of
the ATP-bound pool, lying between zero and one. -/
theorem sensor_window (hk : ∀ i, 0 < k i) (h : Window k E 0 u y) :
    ratio k * (y u 0 - y 0 0) ≤
      y u 3 - y 0 3 + k 4 / (k 3 + k 4) * (y u 2 - y 0 2) := by
  let w := k 4 / (k 3 + k 4)
  let g := fun t => y t 3 + w * y t 2 - ratio k * y t 0
  let d := fun t => ratio k * (k 0 * y t 0)
  have hp := add_pos (hk 3) (hk 4)
  have ha : 0 < ratio k := div_pos (mul_pos (hk 2) (hk 4)) (mul_pos (hk 1) hp)
  have hb : k 1 * ratio k = w * k 2 := by
    have h₁ := hk 1
    unfold ratio w
    field_simp
  have hw : w * (k 3 + k 4) = k 4 := div_mul_cancel₀ _ hp.ne'
  have der (t) (ht : t ∈ Icc 0 u) : HasDerivAt g (d t) t := by
    have hv := hasDerivAt_pi.mp (h.path t ht)
    have hr : y t 4 + y t 5 + y t 6 + y t 7 = 0 := congrFun (h.totals t ht) 1
    have hn := h.ne t ht
    have hz : y t 4 = 0 ∧ y t 5 = 0 ∧ y t 6 = 0 ∧ y t 7 = 0 := by
      have hn' (i) : 0 ≤ y t i := hn i
      constructor <;> [skip; constructor <;> [skip; constructor]] <;>
        linarith only [hr,hn' 4,hn' 5,hn' 6,hn' 7]
    convert ((hv 3).add ((hv 2).const_mul w)).sub ((hv 0).const_mul (ratio k)) using 1
    norm_num [velocity,envz_field,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,d]
    linarith only [congrArg (fun v => v * y t 1) hb,congrArg (fun v => v * y t 2) hw]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d h.time
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  have hd : 0 ≤ d t := mul_nonneg ha.le (mul_nonneg (hk 0).le (h.ne t (Ioo_subset_Icc_self ht) 0))
  rw [he,sub_zero] at hd
  have hs := (le_div_iff₀ h.time).mp hd
  unfold g w at hs
  linarith only [hs]


/-- An upper bound involving endpoints alone. -/
theorem endpoints (hk : ∀ i, 0 < k i) (h : Window k E 0 u y) :
    ratio k * (y u 0 - y 0 0) ≤ y u 3 - y 0 3 + max 0 (y u 2 - y 0 2) := by
  apply (sensor_window hk h).trans
  apply add_le_add_right
  have hp := add_pos (hk 3) (hk 4)
  apply (mul_le_mul_of_nonneg_left (le_max_right 0 (y u 2 - y 0 2))
    (div_pos (hk 4) hp).le).trans
  exact mul_le_of_le_one_left (le_max_left _ _) ((div_le_one hp).mpr (by linarith [hk 3]))

/-- A single ADP occupancy reading suffices when initially ADP-free. -/
theorem occupancy (hk : ∀ i, 0 < k i) (h : Window k E 0 u y)
    (h₀ : y 0 0 = 0) : (1 + ratio k) * y u 0 ≤ E := by
  have hs := endpoints hk h
  rw [h₀,sub_zero] at hs
  have hu := right_mem_Icc.mpr h.time.le
  have ht : y u 0 + y u 1 + y u 2 + y u 3 + y u 5 + y u 7 = E :=
    congrFun (h.totals u hu) 0
  have hn (i) : 0 ≤ y u i := h.ne u hu i
  have hn' (i) : 0 ≤ y 0 i := h.ne 0 (left_mem_Icc.mpr h.time.le) i
  have hd := max_le (hn 2) (sub_le_self (y u 2) (hn' 2))
  linarith only [ht,hs,hd,hn 1,hn 5,hn 7,hn' 3]

/-- The removal assay may lack ATP. Only the two catalytic signs matter. -/
theorem closed_half (k : Fin 11 → ℝ) (hj : 0 ≤ k 7) (ho : 0 ≤ k 10) (E R s : ℝ)
    (y : ℝ → Fin 8 → ℝ) (hs : 0 < s)
    (hn : ∀ t ∈ Icc 0 s, 0 ≤ y t)
    (hd : ∀ t ∈ Icc 0 s, HasDerivAt y (velocity k 0 E R (y t)) t)
    (hp : 0 < y 0 6 + y 0 7) (hh : 2 * (y s 6 + y s 7) ≤ y 0 6 + y 0 7) :
    Real.log 2 ≤ k 10 * s := by
  let P := fun t => y t 6 + y t 7
  let g := fun t => Real.exp (k 10 * t) * P t
  let d := fun t => Real.exp (k 10 * t) * (k 7 * y t 5 + k 10 * y t 6)
  have der (t) (ht : t ∈ Icc 0 s) : HasDerivAt g (d t) t := by
    have hv := hasDerivAt_pi.mp (hd t ht)
    convert (((hasDerivAt_id' t).const_mul (k 10)).exp).mul ((hv 6).add (hv 7)) using 1
    norm_num [d,velocity,envz_field]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d hs
    (fun t h => (der t h).continuousAt.continuousWithinAt)
    (fun t h => der t (Ioo_subset_Icc_self h))
  have h := hn t (Ioo_subset_Icc_self ht)
  have h₀ : 0 ≤ d t := mul_nonneg (Real.exp_pos _).le
    (add_nonneg (mul_nonneg hj (h 5)) (mul_nonneg ho (h 6)))
  rw [he,sub_zero] at h₀
  have hle := sub_nonneg.mp (show 0 ≤ g s - g 0 by simpa using (le_div_iff₀ hs).mp h₀)
  simp only [g,P,mul_zero,Real.exp_zero,one_mul] at hle
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith only [hle,mul_le_mul_of_nonneg_left hh (Real.exp_pos (k 10 * s)).le]


/-- Total phosphorylated regulator can fall no faster than the entire
sensor pool working at its catalytic rate. -/
theorem capacity (hj : 0 ≤ k 7) (ho : 0 ≤ k 10) (h : Window k E R u y) :
    y 0 6 + y 0 7 - (y u 6 + y u 7) ≤ k 10 * E * u := by
  let g := fun t => y t 6 + y t 7
  let d := fun t => k 7 * y t 5 - k 10 * y t 7
  have der (t) (ht : t ∈ Icc 0 u) : HasDerivAt g (d t) t := by
    have hv := hasDerivAt_pi.mp (h.path t ht)
    convert (hv 6).add (hv 7) using 1
    norm_num [velocity,envz_field,d]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g d h.time
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => der t (Ioo_subset_Icc_self ht))
  have hi := Ioo_subset_Icc_self ht
  have hn (i) : 0 ≤ y t i := h.ne t hi i
  have ht' : y t 0 + y t 1 + y t 2 + y t 3 + y t 5 + y t 7 = E :=
    congrFun (h.totals t hi) 0
  have hb : y t 7 ≤ E := by linarith only [ht',hn 0,hn 1,hn 2,hn 3,hn 5]
  have hs : -(k 10 * E) ≤ d t := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hb ho,mul_nonneg hj (hn 5)]
  rw [he,sub_zero] at hs
  have hl := (le_div_iff₀ h.time).mp hs
  unfold g at hl
  linarith only [hl]


/-- An observable upper bound for the competition ratio. -/
def Capture (k : Fin 11 → ℝ) (b : ℝ) : Prop :=
  ∃ E u y, Window k E 0 u y ∧ y 0 0 < y u 0 ∧
    y u 3 - y 0 3 + max 0 (y u 2 - y 0 2) ≤ b * (y u 0 - y 0 0)

/-- Two ways to certify a lower bound on the catalytic removal rate.
The second permits any decrease, with the sensor concentration known. -/
def Removal (k : Fin 11 → ℝ) (o : ℝ) : Prop :=
  ∃ E R s y, Window k E R s y ∧
    ((0 < y 0 6 + y 0 7 ∧ 2 * (y s 6 + y s 7) ≤ y 0 6 + y 0 7 ∧ o * s ≤ Real.log 2) ∨
      (0 < E ∧ o * E * s ≤ y 0 6 + y 0 7 - (y s 6 + y s 7)))

theorem capture_bound (hk : ∀ i, 0 < k i) {b : ℝ} (h : Capture k b) :
    ratio k ≤ b := by
  obtain ⟨_,_,_,hw,ha,hb⟩ := h
  exact le_of_mul_le_mul_right ((endpoints hk hw).trans hb) (sub_pos.mpr ha)

theorem removal_bound (hj : 0 ≤ k 7) (hc : 0 ≤ k 10) {o : ℝ} (h : Removal k o) :
    o ≤ k 10 := by
  obtain ⟨E,R,s,z,hw,hs⟩ := h
  rcases hs with ⟨hp,hh,ho⟩|⟨he,ho⟩
  · exact le_of_mul_le_mul_right (ho.trans
      (closed_half k hj hc E R s z hw.time hw.ne hw.path hp hh)) hw.time
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right (ho.trans (capacity hj hc hw)) hw.time) he

/-- Transfer from two closed observations to a target system. Only the
two one-sided comparisons are needed across conditions. -/
theorem observed_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    {j l : Fin 11 → ℝ} (hj : ∀ i, 0 < j i) (hl : 0 ≤ l 7) (hl' : 0 ≤ l 10)
    (ha : ratio k ≤ ratio j) (hc : l 10 ≤ k 10)
    {b o : ℝ} (ho : 0 < o) (hb : Capture j b) (hr : Removal l o)
    (ht : b + 9 * (m / o) ≤ 6 / 5) : Cut.ClassGlobal k m E R := by
  have h₁ := ha.trans (capture_bound hj hb)
  have h₂ : o ≤ k 9 + k 10 :=
    ((removal_bound hl hl' hr).trans hc).trans (le_add_of_nonneg_left (hk 9).le)
  have htest : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 := by
    linarith only [h₁,ht,div_le_div_of_nonneg_left hm ho h₂]
  have hu := measured_uniform k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ (Or.inl htest)
  refine ⟨x,hx,tx,?_,hu,measured_stable k m E R f x hk hm hE hx tx hR hf hf₀ hf₁
    (Or.inl htest)⟩
  intro z hz hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {z 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT z rfl hd⟩


/-- A single endpoint fraction can replace the three changes. -/
theorem capture_of_occupancy (h : Window k E 0 u y)
    (h₀ : y 0 0 = 0) (he : 0 < E) {b : ℝ} (hb : 0 ≤ b)
    (ha : E ≤ (1 + b) * y u 0) : Capture k b := by
  have hu := right_mem_Icc.mpr h.time.le
  have ht : y u 0 + y u 1 + y u 2 + y u 3 + y u 5 + y u 7 = E :=
    congrFun (h.totals u hu) 0
  have hn (i) : 0 ≤ y u i := h.ne u hu i
  have hn' (i) : 0 ≤ y 0 i := h.ne 0 (left_mem_Icc.mpr h.time.le) i
  have hd := max_le (hn 2) (sub_le_self (y u 2) (hn' 2))
  refine ⟨E,u,y,h,?_,?_⟩
  · rw [h₀]
    exact pos_of_mul_pos_right (he.trans_le ha) (add_nonneg zero_le_one hb)
  rw [h₀,sub_zero]
  linarith only [ht,ha,hd,hn 1,hn 5,hn 7,hn' 3]

/-- A sensor-only ADP reading and a halving time in a second closed
observation suffice, subject to the two transfer comparisons. -/
theorem two_readings (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    {j l : Fin 11 → ℝ} (hj : ∀ i, 0 < j i) (hl : 0 ≤ l 7) (hl' : 0 ≤ l 10)
    (ha : ratio k ≤ ratio j) (hc : l 10 ≤ k 10)
    {E₁ E₂ R₂ s T : ℝ} {z : ℝ → State}
    (hw : Window j E₁ 0 u y) (he : 0 < E₁) (h₀ : y 0 0 = 0) (hb : E₁ ≤ 2 * y u 0)
    (hv : Window l E₂ R₂ s z) (hp : 0 < z 0 6 + z 0 7)
    (hh : 2 * (z s 6 + z s 7) ≤ z 0 6 + z 0 7)
    (hd : m * T = Real.log 2) (ht : 45 * s ≤ T) : Cut.ClassGlobal k m E R := by
  have hcap : Capture j 1 := capture_of_occupancy hw h₀ he zero_le_one (by linarith only [hb])
  have hrem : Removal l (45 * m) :=
    ⟨E₂,R₂,s,z,hv,Or.inl ⟨hp,hh,by linarith only [hd,mul_le_mul_of_nonneg_left ht hm.le]⟩⟩
  have ho := mul_pos (show (0:ℝ) < 45 by norm_num) hm
  apply observed_global hk hm.le hE hx tx hR hf hf₀ hf₁ hj hl hl' ha hc ho hcap hrem
  field_simp
  linarith


theorem increasing_right {g : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt g v 0) (hv : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 < g t := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hv),
    self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  simp only [zero_add,smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_pos.mpr hp).le)

/-- There is no intrinsic slack in the endpoint comparison on traces
starting ADP-free with stationary ATP occupancy and some free sensor. -/
theorem short_capture (hk : ∀ i, 0 < k i) (h : Window k E 0 u y)
    (ha : y 0 0 = 0) (hz : 0 < y 0 1)
    (ht : HasDerivAt (fun t => y t 2) 0 0) {b : ℝ} (hb : ratio k < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ u ∧ y 0 0 < y t 0 ∧
      y t 3 - y 0 3 + max 0 (y t 2 - y 0 2) ≤ b * (y t 0 - y 0 0) := by
  have hi := left_mem_Icc.mpr h.time.le
  have hn (i) : 0 ≤ y 0 i := h.ne 0 hi i
  have hr : y 0 4 + y 0 5 + y 0 6 + y 0 7 = 0 := congrFun (h.totals 0 hi) 1
  have h₄ : y 0 4 = 0 := by linarith only [hr,hn 4,hn 5,hn 6,hn 7]
  have h₅ : y 0 5 = 0 := by linarith only [hr,hn 4,hn 5,hn 6,hn 7]
  have h₇ : y 0 7 = 0 := by linarith only [hr,hn 4,hn 5,hn 6,hn 7]
  have hd := hasDerivAt_pi.mp (h.path 0 hi)
  have he := (hd 2).unique ht
  have da : HasDerivAt (fun t => y t 0) (k 1 * y 0 1) 0 := by
    simpa [velocity,envz_field,ha,h₇] using hd 0
  have dp : HasDerivAt (fun t => y t 3) (k 4 * y 0 2) 0 := by
    simpa [velocity,envz_field,h₄,h₅] using hd 3
  have hq : 0 < b * (k 1 * y 0 1) - k 4 * y 0 2 := by
    norm_num [velocity,envz_field] at he
    have hp := add_pos (hk 3) (hk 4)
    have h₁ := (div_lt_iff₀ (mul_pos (hk 1) hp)).mp hb
    apply pos_of_mul_pos_right _ hp.le
    linarith only [mul_lt_mul_of_pos_right h₁ hz,congrArg (fun v => k 4 * v) he]
  have dg := (da.const_mul b).sub dp
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h.time),
    increasing_right da (mul_pos (hk 1) hz),increasing_right dg hq,
    increasing_right (dg.sub ht) (by simpa using hq)] with t htu h₀ h₁ h₂
  refine ⟨le_of_lt (show t < u from htu),h₀,?_⟩
  simp only [Pi.sub_apply] at h₁ h₂
  rw [add_max]
  apply max_le <;> linarith only [h₁,h₂]


/-- The capacity inequality is sharp in the short-time limit if all
sensor is initially in the removal complex. -/
theorem short_removal (h : Window k E R u y) (he : 0 < E) (hh : y 0 7 = E)
    {o : ℝ} (ho : o < k 10) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ u ∧ o * E * t ≤ y 0 6 + y 0 7 - (y t 6 + y t 7) := by
  have hi := left_mem_Icc.mpr h.time.le
  have hn (i) : 0 ≤ y 0 i := h.ne 0 hi i
  have ht : y 0 0 + y 0 1 + y 0 2 + y 0 3 + y 0 5 + y 0 7 = E :=
    congrFun (h.totals 0 hi) 0
  have hc : y 0 5 = 0 := by linarith only [ht,hh,hn 0,hn 1,hn 2,hn 3,hn 5]
  have hd := hasDerivAt_pi.mp (h.path 0 hi)
  have dp : HasDerivAt (fun t => -(y t 6 + y t 7) - o * E * t)
      (k 10 * E - o * E) 0 := by
    convert ((hd 6).add (hd 7)).neg.sub ((hasDerivAt_id' 0).const_mul (o * E)) using 1
    norm_num [velocity,envz_field,hc,hh]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h.time),
    increasing_right dp (sub_pos.mpr (mul_lt_mul_of_pos_right ho he))] with t htu hp
  exact ⟨le_of_lt (show t < u from htu),by linarith only [hp]⟩

theorem restrict_window (h : Window k E R u y) {t : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    Window k E R t y := by
  have hs : Icc 0 t ⊆ Icc 0 u := fun _ hv => ⟨hv.1,hv.2.trans htu⟩
  exact ⟨ht,fun v hv => h.ne v (hs hv),fun v hv => h.totals v (hs hv),
    fun v hv => h.path v (hs hv)⟩

/-- Any strict upper bound can be certified on such a sensor trace. -/
theorem capture_exists (hk : ∀ i, 0 < k i) (h : Window k E 0 u y)
    (ha : y 0 0 = 0) (hz : 0 < y 0 1)
    (ht : HasDerivAt (fun t => y t 2) 0 0) {b : ℝ} (hb : ratio k < b) :
    Capture k b := by
  obtain ⟨t,ht',hu,h₀,h₁⟩ := (eventually_mem_nhdsWithin.and
    (short_capture hk h ha hz ht hb)).exists
  exact ⟨E,t,y,restrict_window h ht' hu,h₀,h₁⟩

/-- Any strict lower bound can be certified on such a removal trace. -/
theorem removal_exists (h : Window k E R u y) (he : 0 < E) (hh : y 0 7 = E)
    {o : ℝ} (ho : o < k 10) : Removal k o := by
  obtain ⟨t,ht',hu,h₀⟩ := (eventually_mem_nhdsWithin.and (short_removal h he hh ho)).exists
  exact ⟨E,R,t,y,restrict_window h ht' hu,Or.inr ⟨he,h₀⟩⟩

end LeanTheory.CRN.Design.Critical.Assay
