import ResidenceTwinPools
import LeanTheory.Design.EnvZComplexPeak
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}
open Filters Set
theorem weighted_peak (g : ℝ) (hg₀ : 0 ≤ g) (k : Fin 11 → ℝ) (m E R γ θ : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hy : 8*(1+g)*E ≤ x 6) (hr : x 6 + E ≤ R)
    (hg : γ = 1 / 2 ∨ (x 0 + x 7) / (x 0 + x 7 + x 1) ≤ γ)
    (hd : x 7 / (x 0 + x 7 + x 1) ≤ θ)
    (hz : γ * l.a + θ * l.extra ≤ g)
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
      (y : State) (h : y ∈ T) : -E ≤ l.L y ∧ l.L y ≤ -E + (E + M / x 6 * (g*E)) := by
    refine ⟨(l.range (hk 10).le hK y (ht.nonneg _ h) (ht.totals _ h)).1,?_⟩
    apply (split_upper k m E R M γ θ x hk hm hE hx hM l hg hd ht hy' h).trans
    linarith only [mul_le_mul_of_nonneg_left hz
      (mul_nonneg (zero_le_one.trans hmY) hE.le)]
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
    apply le_antisymm _ hM; linarith only [(abs_le.mp (pool u hu).2.1).2,hy,h₁,h₂,h₄,hM,hE,mul_nonneg hg₀ hE.le,mul_nonneg (zero_le_one.trans hmY) hE.le]
  refine ⟨(bound z hz').trans_eq htop,?_⟩
  apply (split_upper k m E R M γ θ x hk hm hE hx hM l hg hd hS bound hz').trans_eq
  rw [htop,mul_div_cancel_right₀ _ (hx.1 6).ne',mul_assoc]


#print axioms weighted_peak
end
end GlobalEnvZ.Residence
