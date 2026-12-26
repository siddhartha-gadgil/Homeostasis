import BoxClosed
import PolytopeClosed

/-! # Both independent-association theorems in physical time units -/

namespace GlobalEnvZ.Physical
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase LeanTheory.CRN.Design.Critical
open Filter Set Topology
noncomputable section

abbrev Rates := Fin 11 → ℝ
def normalized (k : Rates) : Rates := fun i => k i/k 0

variable {k : Rates} {m E R : ℝ}

theorem velocity_scale (k : Rates) (m E R : ℝ) (x : State) :
    velocity (normalized k) (m/k 0) E R x = (k 0)⁻¹ • velocity k m E R x := by
  ext i
  fin_cases i <;> simp [velocity,normalized,envz_field,div_eq_mul_inv] <;> ring

theorem threshold_scale (hk : ∀ i, 0 < k i) : Growth.Y (normalized k) = Growth.Y k := by
  have h0 := hk 0
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have h10 := hk 10
  unfold Growth.Y envzACRValue
  simp only [normalized,← add_div]
  field_simp

theorem weight_scale (hk : ∀ i, 0 < k i) (x : State) : W (normalized k) x = W k x := by
  have h0 := hk 0
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h9 := hk 9
  have h10 := hk 10
  simp only [W,Sensor.ratio,τ,β,normalized,← add_div]
  field_simp

theorem core_scale {S : Set State} (hS : Core k m E R S) :
    Core (normalized k) (m/k 0) E R S := by
  refine ⟨hS.compact,hS.totals,hS.nonneg,?_⟩
  intro z hz
  obtain ⟨y,hy,hn,hd⟩ := hS.lift z hz
  refine ⟨fun t => y (t/k 0),by simpa,fun t => hn _,?_⟩
  intro t
  rw [velocity_scale]
  simpa [Function.comp_def] using (hd (t/k 0)).scomp t ((hasDerivAt_id' t).div_const (k 0))

theorem isolated (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hs : m = 0 → Growth.Y k < R)
    (hc : Box.Rates (normalized k) ∨ Ball.Paired (normalized k)) : Isolated k m E R := by
  have hp (i) : 0 < normalized k i := div_pos (hk i) (hk 0)
  have hat : ∃ x, Attractor (normalized k) (m/k 0) E R x := by
    rcases hm.eq_or_lt with h|h
    · subst m
      rw [zero_div]
      have ht : Growth.Y (normalized k) < R := by rw [threshold_scale hk]; exact hs rfl
      rcases hc with h|h
      · obtain ⟨x,hx,tx⟩ := Box.closed_exists h he ht
        exact ⟨x,Box.closed_attractor h he hx tx⟩
      · obtain ⟨x,hx,tx⟩ := Ball.closed_exists h he ht
        exact ⟨x,Ball.closed_attractor h he hx tx⟩
    · have hd := div_pos h (hk 0)
      obtain ⟨x,hx⟩ := Growth.equilibrium_exists hp hd he hr
      have tx := equilibrium_totals hd x hx.2
      exact ⟨x,hc.elim (fun hb => Box.attractor hb hd hx tx)
        (fun hb => Ball.attractor hb hd hx tx)⟩
  obtain ⟨x,hat⟩ := hat
  intro S hS hw
  have hl := hat S (core_scale hS) (by
    intro h z hz
    rw [weight_scale hk]
    exact hw ((div_eq_zero_iff.mp h).resolve_right (hk 0).ne') z hz)
  exact fun y hy z hz => (hl y hy).trans (hl z hz).symm

#print axioms isolated

/-- With positive growth the initial totals are unrestricted. At zero
growth above threshold the stationary corner is excluded from attraction. -/
theorem independent (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hc : Box.Rates (normalized k) ∨ Ball.Paired (normalized k))
    (hs : m = 0 → Growth.Y k < R) :
    ∃ x : State, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧
      (∀ y : ℝ → State, Sensor.admissible m E R (y 0) →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        Tendsto y atTop (𝓝 x)) ∧
      (∀ A : Set State, IsCompact A → (∀ z ∈ A, Sensor.admissible m E R z) →
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → State, y 0 ∈ A →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, T ≤ t → dist (y t) x < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → State, 0 ≤ y 0 →
        (m = 0 → envzCons (y 0) = ![E,R]) → dist (y 0) x < r →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, 0 ≤ t → dist (y t) x < ε) := by
  obtain ⟨x,hat,ht,hn,hw,hv⟩ := attractor hk he hr hm hs (isolated hk hm he hr hs hc)
  have hx := Critical.interior hk he hr hm x ht hn hw hv
  have hu := uniform hk hm he hr hs x hat
  refine ⟨x,hx,ht,?_,hu,stable hk hm he hr hs x hat hx ht⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

#print axioms independent
end
end GlobalEnvZ.Physical
