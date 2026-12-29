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

theorem small_capture (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (adp : 20*max (k 0) (k 4) ≤ k 1) (cat : 20*k 4 ≤ min (k 7) (k 10)) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∀ m, 0 ≤ m → Cut.ClassGlobal (capture k c) m E R := by
  have pos := half_pos hr
  have yp := Growth.Y_pos hk
  refine ⟨min (limitRate k E R (R/2)) (R/2*k 2/Growth.Y k),
    lt_min (limit_pos hk pos) (div_pos (mul_pos pos (hk 2)) yp),?_⟩
  intro c hc le m hm
  have e : Growth.Y (capture k c)*k 2 = c*Growth.Y k := by
    norm_num [Growth.Y,envzACRValue,capture,Function.update]
    ring
  apply below_limit (capture_pos hk hc) hm he pos
  · apply le_of_mul_le_mul_right _ (hk 2)
    linarith only [e,(le_div_iff₀ yp).mp (le_min_iff.mp le).2]
  · simpa [capture,Function.update] using adp
  · simpa [limitRate,capture,Function.update] using (le_min_iff.mp le).1
  · simpa [capture,Function.update] using cat

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.tune_target
#print axioms Rim.Window.Mobile.below_limit
#print axioms Rim.Window.Mobile.fixed_target
#print axioms Rim.Window.Mobile.small_capture
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
