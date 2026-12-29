import NetSlowCoreBoundaryWindowMobileTrade
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M ε θ ξ : ℝ} {w : Six}

def capture (k : Nine.Rates) (c : ℝ) : Nine.Rates :=
  Function.update k 2 c

def tune (k : Nine.Rates) (y : ℝ) : Nine.Rates :=
  Function.update k 8 (k 8*Growth.Y k/y)

theorem tune_target (hk : ∀ i, 0 < k i) {y : ℝ} (hy : 0 < y) :
    Growth.Y (tune k y) = y := by
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have g := hk 8
  have n := hk 9
  have o := hk 10
  norm_num [Growth.Y,envzACRValue,tune,Function.update]
  field_simp

def limitRate (k : Nine.Rates) (E R δ : ℝ) :=
  δ^2*min 1 (δ*k 5*k 7/(8*k 4*(k 6+k 7)))*(k 3+k 4) /
    (3*(max δ (max (7*E) (2/9*R+E)))^2)

theorem below_limit {δ : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (pos : 0 < δ) (hr : Growth.Y k+δ ≤ R)
    (adp : 20*max (k 0) (k 4) ≤ k 1)
    (atp : k 2 ≤ limitRate k E R δ)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  apply joint_excess_global hk hm he pos hr adp _ cat
  have a := le_max_left δ (max (7*E) (2/9*Growth.Y k+E))
  have b := le_max_left δ (max (7*E) (2/9*R+E))
  have l := max_le_max le_rfl (max_le_max le_rfl
    (show 2/9*Growth.Y k+E ≤ 2/9*R+E by linarith) (a := 7*E)) (a := δ)
  unfold limitRate at atp
  linarith only [(le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (pos.trans_le b)))).mp atp,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos.le.trans a) l 2) (hk 2).le]

theorem limit_pos {δ : ℝ} (hk : ∀ i, 0 < k i) (pos : 0 < δ) :
    0 < limitRate k E R δ := by
  unfold limitRate
  have a := hk 3
  have b := hk 4
  have c := hk 5
  have d := hk 6
  have j := hk 7
  positivity

def captureLimit (k : Nine.Rates) (E R δ : ℝ) :=
  min (limitRate k E R δ) (δ*k 1*(k 3+k 4)/(40*k 4*max δ (max (7*E) (2/9*R+E))))

def exchange (k : Nine.Rates) (R δ : ℝ) :=
  20*k 4 ≤ k 1 ∨ 30*k 5*k 7*R ≤ (46/5*k 1-126*k 0)*(k 6+k 7) ∨
    8*k 4*(k 6+k 7) ≤ δ*k 5*k 7

def cutoff (k : Nine.Rates) (L δ : ℝ) :=
  min (δ^2*min 1 (δ*k 5*k 7/(8*k 4*(k 6+k 7)))*(k 3+k 4)/(3*L^2))
    (δ*k 1*(k 3+k 4)/(40*k 4*L))

def wide (k : Nine.Rates) (E R δ : ℝ) :=
  max (max δ (max (7*E) (2/9*R+E))) (24*k 5*δ*E/k 1)

theorem below_cutoff {L δ : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (pos : 0 < δ) (hr : Growth.Y k+δ ≤ R) (adp : 20*k 0 ≤ k 1)
    (low : δ ≤ L) (leL : max (7*E) (2/9*R+E) ≤ L)
    (ex : 24*k 5*δ*E ≤ k 1*L ∨ exchange k R δ)
    (atp : k 2 ≤ cutoff k L δ)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  let ξ := min 1 (δ*k 5*k 7/(8*k 4*(k 6+k 7)))
  have lp := pos.trans_le low
  have ep := div_pos pos lp
  have dp := mul_pos (mul_pos (show (0:ℝ) < 8 by norm_num) (hk 4)) (add_pos (hk 6) (hk 7))
  have xp : 0 < ξ := lt_min one_pos (div_pos (mul_pos (mul_pos pos (hk 5)) (hk 7)) dp)
  have bound {z : ℝ} (le : z ≤ max (7*E) (2/9*R+E)) : δ/L*z ≤ δ :=
    (mul_le_mul_of_nonneg_left (le.trans leL) ep.le).trans_eq (div_mul_cancel₀ _ lp.ne')
  have one := (div_le_one lp).mpr low
  have sm : ξ ≤ 1 := min_le_left _ _
  obtain ⟨atm,ld⟩ := le_min_iff.mp atp
  have q : 3*k 2 ≤ (δ/L)^2*ξ*(k 3+k 4) := by
    rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos lp)]
    rw [mul_comm 3, mul_assoc]
    exact (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos lp))).mp atm
  have load : 40*k 4*k 2 ≤ δ/L*k 1*(k 3+k 4) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ lp]
    have h := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<40) (hk 4)) lp)).mp ld
    linarith only [h]
  have room : (1+δ/L/9)*Growth.Y k+δ/L*E/2+4*ξ*k 4*(k 6+k 7)/(k 5*k 7) ≤ R := by
    have eff : ξ ≤ δ*k 5*k 7/(8*k 4*(k 6+k 7)) := min_le_right _ _
    have b : 4*ξ*k 4*(k 6+k 7)/(k 5*k 7) ≤ δ/2 :=
      (div_le_iff₀ (mul_pos (hk 5) (hk 7))).mpr (by linarith only [(le_div_iff₀ dp).mp eff])
    linarith only [bound (le_max_right _ _),b,hr,mul_le_mul_of_nonneg_left
      (show Growth.Y k ≤ R by linarith) ep.le]
  have small : (24*k 5*(δ/L)*E ≤ k 1 ∨ 20*k 4 ≤ k 1 ∨
      30*k 5*k 7*R ≤ (46/5*k 1-126*k 0)*(k 6+k 7)) ∨ 8*k 4*(k 6+k 7) ≤ δ*k 5*k 7 := by
    rcases ex with load|rest
    · left
      left
      rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ lp]
      exact load
    rw [exchange,← or_assoc] at rest
    exact rest.imp_left Or.inr
  rcases small with slow|fast
  · exact joint_load ep one xp sm hk hm he room (by linarith only [bound (le_max_left _ _),hr])
      adp load slow q cat
  have id : ξ = 1 := min_eq_left ((one_le_div dp).mpr fast)
  rw [id, mul_one] at room q
  apply relative_capture_global ep one hk hm he room adp load _ cat
  linarith only [q,hk 2]

theorem below_capture_limit {δ : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (pos : 0 < δ) (hr : Growth.Y k+δ ≤ R) (adp : 20*k 0 ≤ k 1) (ex : exchange k R δ)
    (atp : k 2 ≤ captureLimit k E R δ)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  exact below_cutoff hk hm he pos hr adp (le_max_left _ _)
    ((le_max_right _ _)) (Or.inr ex) atp cat

theorem all_transfer {δ : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (pos : 0 < δ) (hr : Growth.Y k+δ ≤ R) (adp : 20*k 0 ≤ k 1)
    (atp : k 2 ≤ cutoff k (wide k E R δ) δ)
    (cat : 20*k 4 ≤ min (k 7) (k 10)) : Cut.ClassGlobal k m E R := by
  refine below_cutoff hk hm he pos hr adp ?_ ?_ (Or.inl ?_) atp cat
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  exact (div_le_iff₀' (hk 1)).mp (le_max_right _ _)

theorem capture_pos {c : ℝ} (hk : ∀ i, 0 < k i) (hc : 0 < c) :
    ∀ i, 0 < capture k c i := by
  intro i
  by_cases hi : i = 2
  · simpa [capture,hi] using hc
  simpa [capture,hi] using hk i

theorem fixed_target {δ : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (pos : 0 < δ)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    0 < limitRate k E R δ ∧
    ∀ c, 0 < c → c ≤ limitRate k E R δ → ∀ y, 0 < y → y+δ ≤ R →
      Growth.Y (tune (capture k c) y) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (tune (capture k c) y) m E R := by
  refine ⟨limit_pos hk pos,?_⟩
  intro c hc le y hy hr
  have p := capture_pos hk hc
  have target := tune_target p hy
  refine ⟨target,?_⟩
  intro m hm
  apply below_limit _ hm he pos (by rwa [target])
  · simpa [tune,capture,Function.update] using adp
  · simpa [limitRate,tune,capture,Function.update] using le
  · simpa [tune,capture,Function.update] using cat
  intro i
  by_cases hi : i = 8
  · simpa [tune,hi] using div_pos (mul_pos (p 8) (Growth.Y_pos p)) hy
  simpa [tune,hi] using p i

theorem cutoff_pos {δ L : ℝ} (hk : ∀ i, 0 < k i) (pos : 0 < δ) (low : δ ≤ L) :
    0 < cutoff k L δ := by
  have a := hk 3
  have b := hk 4
  have c := hk 5
  have d := hk 6
  have j := hk 7
  have g := hk 1
  have l := pos.trans_le low
  unfold cutoff
  positivity

theorem small_capture_relative (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (adp : 20*k 0 ≤ k 1) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∀ m, 0 ≤ m → Cut.ClassGlobal (capture k c) m E R := by
  have pos := half_pos hr
  have yp := Growth.Y_pos hk
  refine ⟨min (cutoff k (wide k E R (R/2)) (R/2)) (R/2*k 2/Growth.Y k),
    lt_min (cutoff_pos hk pos ((le_max_left _ _).trans (le_max_left _ _))) (div_pos (mul_pos pos (hk 2)) yp),?_⟩
  intro c hc le m hm
  have e : Growth.Y (capture k c)*k 2 = c*Growth.Y k := by
    norm_num [Growth.Y,envzACRValue,capture,Function.update]
    ring
  apply all_transfer (capture_pos hk hc) hm he pos
  · apply le_of_mul_le_mul_right _ (hk 2)
    linarith only [e,(le_div_iff₀ yp).mp (le_min_iff.mp le).2]
  · simpa [capture,Function.update] using adp
  · simpa [cutoff,wide,capture,Function.update] using (le_min_iff.mp le).1
  · simpa [capture,Function.update] using cat

theorem small_capture (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∀ m, 0 ≤ m → Cut.ClassGlobal (capture k c) m E R := by
  exact small_capture_relative hk he hr (by linarith [le_max_left (k 0) (k 4)]) cat

theorem cutoff_target {L δ : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (pos : 0 < δ)
    (adp : 20*k 0 ≤ k 1) (low : δ ≤ L) (leL : max (7*E) (2/9*R+E) ≤ L)
    (ex : 24*k 5*δ*E ≤ k 1*L ∨ exchange k R δ) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    0 < cutoff k L δ ∧
    ∀ c, 0 < c → c ≤ cutoff k L δ → ∀ y, 0 < y → y+δ ≤ R →
      Growth.Y (tune (capture k c) y) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (tune (capture k c) y) m E R := by
  refine ⟨cutoff_pos hk pos low,?_⟩
  intro c hc le y hy hr
  have p := capture_pos hk hc
  have target := tune_target p hy
  refine ⟨target,?_⟩
  intro m hm
  apply below_cutoff _ hm he pos (by rwa [target]) (by simpa [tune,capture,Function.update] using adp) low leL
  · simpa [exchange,tune,capture,Function.update] using ex
  · simpa [cutoff,tune,capture,Function.update] using le
  · simpa [tune,capture,Function.update] using cat
  intro i
  by_cases hi : i = 8
  · simpa [tune,hi] using div_pos (mul_pos (p 8) (Growth.Y_pos p)) hy
  simpa [tune,hi] using p i

theorem exchange_target {δ : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (pos : 0 < δ)
    (adp : 20*k 0 ≤ k 1) (ex : exchange k R δ) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    0 < captureLimit k E R δ ∧
    ∀ c, 0 < c → c ≤ captureLimit k E R δ → ∀ y, 0 < y → y+δ ≤ R →
      Growth.Y (tune (capture k c) y) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (tune (capture k c) y) m E R := by
  exact cutoff_target hk he pos adp (le_max_left _ _) (le_max_right _ _) (Or.inr ex) cat

theorem any_target {δ : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (pos : 0 < δ)
    (adp : 20*k 0 ≤ k 1) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    0 < cutoff k (wide k E R δ) δ ∧
    ∀ c, 0 < c → c ≤ cutoff k (wide k E R δ) δ → ∀ y, 0 < y → y+δ ≤ R →
      Growth.Y (tune (capture k c) y) = y ∧
      ∀ m, 0 ≤ m → Cut.ClassGlobal (tune (capture k c) y) m E R := by
  refine cutoff_target hk he pos adp ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) (Or.inl ?_) cat
  exact (div_le_iff₀' (hk 1)).mp (le_max_right _ _)

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.tune_target
#print axioms Rim.Window.Mobile.below_limit
#print axioms Rim.Window.Mobile.fixed_target
#print axioms Rim.Window.Mobile.small_capture
#print axioms Rim.Window.Mobile.exchange_target
#print axioms Rim.Window.Mobile.all_transfer
#print axioms Rim.Window.Mobile.small_capture_relative
#print axioms Rim.Window.Mobile.any_target
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
