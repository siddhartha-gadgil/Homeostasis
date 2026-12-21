/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPairedRates
public import LeanTheory.Design.EnvZComplexGlobal

/-! # Global convergence with sparse removal occupancy -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Damping

open Phase Sensor Filters Set

/-- Bootstrap from an unknown output maximum, uniformly in the removal rates. -/
theorem scaled_peak (k : Fin 11 → ℝ) (m E R γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    {W : ℝ} (he : E ≤ W) (hy : 6 * W ≤ x 6) (hr : x 6 + E ≤ R)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ)
    (hz : (γ * l.a + θ * l.extra) * E ≤ 1.2 * W)
    (S : Set State) (hS : Core k m E R S)
    (hb : m = 0 → ∀ u ∈ S, l.W u < R + E) (z : State) (hz' : z ∈ S) :
    z 6 ≤ 2 * x 6 ∧ l.L z ≤ 2 * (γ * l.a + θ * l.extra) * E := by
  obtain ⟨u,hu,hmax⟩ := hS.compact.exists_isMaxOn ⟨z,hz'⟩
    (show Continuous (fun v : State => v 6) by fun_prop).continuousOn
  let M := max (2 * x 6) (u 6)
  have hM : 2 * x 6 ≤ M := le_max_left _ _
  have hM' : x 6 ≤ M := by linarith [hx.1 6]
  have bound (y : State) (h : y ∈ S) : y 6 ≤ M := (hmax h).trans (le_max_right _ _)
  have hmY : 1 ≤ M / x 6 := (one_le_div (hx.1 6)).mpr hM'
  have hK : k 10 ≤ (freeze k x hk hx.1).K := le_add_of_nonneg_left (hk 9).le
  have range {T : Set State} (ht : Core k m E R T) (hy' : ∀ y ∈ T, y 6 ≤ M)
      (y : State) (h : y ∈ T) : -E ≤ l.L y ∧ l.L y ≤ -E + (E + M / x 6 * (1.2 * W)) := by
    refine ⟨(l.range (hk 10).le hK y (ht.nonneg _ h) (ht.totals _ h)).1,?_⟩
    apply (split_upper k m E R M γ θ x hk hm hE hx hM l hg hd ht hy' h).trans
    linarith only [mul_le_mul_of_nonneg_left hz
      (zero_le_one.trans hmY)]
  have hX := range (stationary_core hx tx) (fun v (hv : v ∈ ({x} : Set State)) =>
    by rw [show v = x from hv]; exact hM') x rfl
  have pool := pool_core_width k m E R 1 x hk hm hE hx tx l (by simpa using hr)
    zero_le_one le_rfl S hS.compact hS.totals hS.nonneg hb (by
      intro y h
      obtain ⟨g,hg,hcl,hd⟩ := hS.lift y h
      exact ⟨⟨g,continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt⟩,hg,hcl,
        fun s => hasDerivAt_pi.mp (hd s)⟩) _ _ hX (range hS bound)
  have htop : M = 2 * x 6 := by
    have h₁ := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hmY)
    have h₂ : M / x 6 * x 6 = M := div_mul_cancel₀ _ (hx.1 6).ne'
    rcases le_total (u 6) (2 * x 6) with h|h
    · exact max_eq_left h
    have h₄ : M = u 6 := max_eq_right h
    apply le_antisymm _ hM; linarith only [(abs_le.mp (pool u hu).2.1).2,hy,h₁,h₂,h₄,hM,hE,he]
  refine ⟨(bound z hz').trans_eq htop,?_⟩
  apply (split_upper k m E R M γ θ x hk hm hE hx hM l hg hd hS bound hz').trans_eq
  rw [htop,mul_div_cancel_right₀ _ (hx.1 6).ne',mul_assoc]

theorem sparse_peak (k : Fin 11 → ℝ) (m E R γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hy : 6 * E ≤ x 6) (hr : x 6 + E ≤ R)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ)
    (hz : γ * l.a + θ * l.extra ≤ 1.2)
    (S : Set State) (hS : Core k m E R S)
    (hb : m = 0 → ∀ u ∈ S, l.W u < R + E) (z : State) (hz' : z ∈ S) :
    z 6 ≤ 2 * x 6 ∧ l.L z ≤ 2 * (γ * l.a + θ * l.extra) * E := by
  exact scaled_peak k m E R γ θ x hk hm hE hx tx l le_rfl hy hr hg hd
    (mul_le_mul_of_nonneg_right hz hE.le) S hS hb z hz'

theorem sparse_budget (k : Fin 11 → ℝ) (m E R γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : 0 < γ)
    (hx : Growth.PositiveSteady k m E R x) (l : Potential (freeze k x hk hx.1) (k 10))
    {G L Z : ℝ} (ha : 2 * γ * Sensor.ratio k ≤ G) (he : 2 * θ * l.extra ≤ L)
    (hd : Allowance Z G L)
    (hr : x 5 + x 6 + x 7 ≤ 2 * (1 / 4) * x 4) :
    let z := 2 * (γ * l.a + θ * l.extra)
    let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
    let v := l.rate * x 3 / x 4
    z ≤ Z ∧ v / (m + u + v) ≤ 1 / 4 * (Z - z) := by
  intro z u v
  let q := freeze k x hk hx.1
  let w := 1 + l.p - l.rate / k 7
  have hα : 0 < competition q := div_pos (mul_pos q.hC q.hF) (mul_pos q.hB (add_pos q.hD q.hF))
  have hg : 0 < G := (mul_pos (mul_pos (by norm_num) hs) hα).trans_le ha
  obtain ⟨hw,ht,_⟩ := accounting l
  have hw' : 0 ≤ w := le_trans (mul_nonneg l.nonneg
    (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le) hw.ge
  have hc : 0 ≤ cycle q := (add_pos (div_pos (add_pos (add_pos q.hC q.hD) q.hF)
    (mul_pos q.hC q.hF)) (one_div_pos.mpr q.hJ)).le
  have hl : l.a ≤ competition q * (1 - w) := by
    have hu : 1 / competition q * l.a ≤ 1 - (1 + l.p - l.rate / q.J) := by
      linarith only [hw,ht,mul_nonneg l.nonneg hc]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hα] at hu
    rw [mul_comm]
    exact hu
  have hn : 0 ≤ 1 - w := nonneg_of_mul_nonneg_right
    ((l.bounds (hk 10).le).1.trans hl) hα
  have hz : z ≤ G * (1 - w) + L := by
    change 2 * γ * competition q ≤ G at ha
    linarith only [he,mul_le_mul_of_nonneg_left hl hs.le,mul_le_mul_of_nonneg_right ha hn]
  obtain ⟨hz',hc'⟩ := scaled_cost hg hw' hz hd
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hb := (share_of_width k m E R x hk hm hx l (2 - 2 * w)
    (by unfold w; linarith) hr).2
  exact ⟨hz',(fraction_share hw' (add_pos_of_nonneg_of_pos hm hu) hv hb).trans hc'⟩

/-- At high phosphorylation the required exit rate decreases in proportion
to the conditional occupancy of the removal complex. -/
theorem absolute_sparse (k : Fin 11 → ℝ) (m E R f γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    {W : ℝ} (hew : E ≤ W) (hR : 35 * W ≤ R) (hf : x 6 + x 7 = f * R)
    (lo : 8.4 * W ≤ f * R) (hf₁ : f ≤ 3 / 10)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ) (hs : θ ≤ 1 / 2)
    (ha : γ * Sensor.ratio k * E ≤ W)
    (hslow : 2 * θ * m * (x 6 + E) ≤ 2 * θ * k 9 * E + 0.4 * (k 9 + k 10) * W) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have hi := mul_le_mul_of_nonneg_right hf₁ hr.le
  have hX := add_pos (hx.1 0) (hx.1 7)
  have hZ := add_pos hX (hx.1 1)
  have hu : x 0 + x 7 + x 1 ≤ E := by linarith [hx.1 2,hx.1 3,hx.1 5]
  have hpos := (div_pos (hx.1 7) hZ).le.trans hd
  have h₇ := ((div_le_iff₀ hZ).mp hd).trans (mul_le_mul_of_nonneg_left hu hpos)
  have hh : x 7 ≤ E / 2 := by linarith [mul_le_mul_of_nonneg_right hs hE.le]
  have hγ : 0 < γ := by
    rcases hg with h|h
    · rw [h]; norm_num
    exact (div_pos hX hZ).trans_le h
  have hα : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have hsign : Sensor.ratio k * (x 0 + x 7) ≤ x 6 := by
    have hb : x 0 + x 7 ≤ 2 * γ * E := by
      rcases hg with h|h
      · rw [h]; linarith [hx.1 1]
      linarith only [((div_le_iff₀ hZ).mp h).trans (mul_le_mul_of_nonneg_left hu hγ.le),hX]
    linarith only [mul_le_mul_of_nonneg_left hb hα.le,ha,hew,
      lo,hf,hR,hh,hE]
  obtain ⟨l⟩ := occupied_potential k m E R x hk hm hx hsign
  have hl := (l.bounds (hk 10).le).1
  have hd' : 0 ≤ l.extra := le_max_left _ _
  have H := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
    (fun i => (hx.1 i).le) tx).1
  have hrate : l.rate * E ≤ m * (x 6 + E) := by
    rw [potential_rate k m E R x hk hx l tx]
    exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith) hm
  have hw₀ := hE.trans_le hew
  let γ₀ := γ * E / W
  let θ₀ := θ * E / W
  have hγ₀ : 0 < γ₀ := div_pos (mul_pos hγ hE) hw₀
  have hθ₀ : 0 ≤ θ₀ := div_nonneg (mul_nonneg hpos hE.le) hw₀.le
  have eg : γ₀ * W = γ * E := div_mul_cancel₀ _ hw₀.ne'
  have et : θ₀ * W = θ * E := div_mul_cancel₀ _ hw₀.ne'
  have hcost : 2 * θ₀ * l.extra ≤ 0.4 := by
    apply le_of_mul_le_mul_right _ hw₀
    rw [show 2 * θ₀ * l.extra * W = 2 * θ * E * l.extra by
      linarith only [congrArg (fun t => l.extra * t) et]]
    unfold Potential.extra
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * θ * E),mul_zero]
    apply max_le (by positivity)
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (freeze k x hk hx.1).hK]
    change 2 * θ * E * (k 10 + l.rate) ≤ (0.4 * W + 2 * θ * E) * (k 9 + k 10)
    linarith only [hslow,mul_le_mul_of_nonneg_left hrate hpos]
  let z := 2 * (γ₀ * l.a + θ₀ * l.extra)
  have hz : 0 ≤ z := by unfold z; positivity
  have ez : z * W = 2 * (γ * l.a + θ * l.extra) * E := by
    unfold z
    linarith only [congrArg (fun t => l.a * t) eg,congrArg (fun t => l.extra * t) et]
  have hb₀ : 2 * γ₀ * Sensor.ratio k ≤ 2 := by
    apply le_of_mul_le_mul_right _ hw₀
    linarith only [ha,congrArg (fun t => t * Sensor.ratio k) eg]
  obtain ⟨hz',hj⟩ := sparse_budget k m E R γ₀ θ₀ x hk hm hγ₀ hx l (G := 2) (Z := 2.4)
    hb₀ hcost ⟨by norm_num,by norm_num,Or.inl le_rfl⟩
    (by linarith [hx.1 2,hx.1 3,hx.1 7])
  let R₀ := min R ((x 6 + x 7) * (25 / 6))
  have hle : R₀ ≤ R := min_le_left _ _
  have h₀ : 35 * W ≤ R₀ := le_min hR (by linarith only [lo,hf])
  have hup : x 6 + x 7 ≤ 0.30 * R₀ := by
    unfold R₀
    rcases le_total R ((x 6 + x 7) * (25 / 6)) with hp|hp
    · rw [min_eq_left hp]; linarith only [hi,hf]
    rw [min_eq_right hp]; linarith only [hx.1 6,hx.1 7]
  obtain ⟨ρ,Y,a,b,n,t,g₀⟩ := ScaledShare.sucrose W R₀ (x 6) (x 4) (x 7)
    (hx.1 7).le hw₀ h₀ (by linarith only [show R₀ ≤ (x 6 + x 7) * (25 / 6) from min_le_right _ _])
    hup (by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7])
  have g := extend_band hle g₀
  obtain ⟨h₁,h₂,h₃,h₄,hgain⟩ := ScaledShare.band_gain 2.4 W R (x 6) (x 4) (x 7) ρ Y a b n t z
    hw₀ (hx.1 6) (hx.1 4) (by linarith) hz hz' g
  have hw : Width l x E ((1 + z - 2 * z * (max 0 (x 7 - W / 2) / W)) * W) := by
    right; left; right
    rw [max_eq_left (show x 7 - W / 2 ≤ 0 by linarith),zero_div,mul_zero,sub_zero]
    rcases hg with h|h
    · right
      rw [h] at ez
      linarith only [mul_le_mul_of_nonneg_left h₇ hd',hew,ez]
    left
    have h₀ := ((div_le_iff₀ hZ).mp h).trans (mul_le_mul_of_nonneg_left hu hγ.le)
    linarith only [mul_le_mul_of_nonneg_left h₇ hd',mul_le_mul_of_nonneg_left h₀ hl,hew,ez]
  apply from_endpoints k m E R ρ x hk hm hE hr hx tx l
    (by linarith only [g.pool,hew]) g.low g.high ((1+z)*W)
  · intro S hS hb y hy'
    have hupp := (scaled_peak k m E R γ θ x hk hm hE hx tx l hew (by linarith)
      (by linarith [hx.1 7]) hg hd
      (by linarith only [ez,mul_le_mul_of_nonneg_right hz' hw₀.le]) S hS hb y hy').2
    linarith only [hupp,ez,hew]
  intro Y' _ _ _ _ y ty _ hy
  have hρ := g.low
  apply endpoint_share k m E R _ x hk hm hE hx tx l hj y ty _ _ _ h₁ h₂ h₃ h₄
    1.012 _ ((1+z)*W + ρ*W) ((1+z)*W + W) (by norm_num)
    (by positivity) (by positivity) hw
  · intro i
    obtain ⟨hy₁,hy₂⟩ := hy i
    exact ⟨hy₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hew hρ)),
      hy₂.trans (add_le_add le_rfl hew)⟩
  apply lt_of_le_of_lt _ hgain
  exact mul_le_mul_of_nonneg_left (enlarge_gain ((one_div_pos.mpr (hx.1 6)).le.trans h₁)
    ((one_div_pos.mpr (hx.1 4)).le.trans h₂)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hz')) hew) (by norm_num)

theorem scaled_sparse (k : Fin 11 → ℝ) (m E R f γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    {W : ℝ} (hew : E ≤ W) (hR : 35 * W ≤ R) (hf : x 6 + x 7 = f * R)
    (hf₀ : 0.24 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ) (hs : θ ≤ 1 / 2)
    (ha : γ * Sensor.ratio k * E ≤ W)
    (hslow : 2 * θ * m * (x 6 + E) ≤ 2 * θ * k 9 * E + 0.4 * (k 9 + k 10) * W) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith only [hE,hew,hR]
  exact absolute_sparse k m E R f γ θ x hk hm hE hx tx hew hR hf
    (by linarith only [hR,mul_le_mul_of_nonneg_right hf₀ hr.le]) hf₁ hg hd hs ha hslow

/-- At high phosphorylation the required exit rate decreases in proportion
to the conditional occupancy of the removal complex. -/
theorem sparse_global (k : Fin 11 → ℝ) (m E R f γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 35 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 0.24 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ) (hs : θ ≤ 1 / 2)
    (ha : γ * Sensor.ratio k ≤ 1)
    (hslow : 2 * θ * m * (x 6 + E) ≤ (2 * θ * k 9 + 0.4 * (k 9 + k 10)) * E) :
    Cut.ClassGlobal k m E R := by
  exact scaled_sparse k m E R f γ θ x hk hm hE hx tx le_rfl hR hf hf₀ hf₁ hg hd hs
    (by linarith only [mul_le_mul_of_nonneg_right ha hE.le]) (by linarith only [hslow])

end LeanTheory.CRN.Design.Critical.Damping
