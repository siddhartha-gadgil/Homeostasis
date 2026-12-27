import AreaBasin
import ChemicalGlobal
import EnvZVerified

namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Set Filter Topology
noncomputable section

variable {k : Nine.Rates} {m E R : ℝ} {p : Species} {z y : ℝ → Species}

/-- Transfer local exponential stability from the Hurwitz certificate
to the relative basin on the prescribed totals. -/
theorem local_trap (hk : ∀ i, 0 < k i) (hm : 0 < m) (hx : Growth.PositiveSteady k m E R p) :
    Trap k m E R p := by
  obtain ⟨d,hd,c,hc,K,hK,bound⟩ := Growth.Jacobian.balanced_growing_local hk hm hx
  intro ε he
  refine ⟨min d (ε/(K+1)),by positivity,?_⟩
  intro y h hy
  rw [dist_eq_norm] at hy
  have est (t : ℝ) (ht : 0 ≤ t) :
      ‖y t-p‖^2 ≤ K * Real.exp (-c*t) * ‖y 0-p‖^2 :=
    bound y (t+1) (fun s hs => (h s hs.1).2.2.hasDerivWithinAt)
      (lt_min_iff.mp hy).1 t ⟨ht,by linarith⟩
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro r hr
    have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul K).mul_const (‖y 0-p‖^2)
    rw [mul_zero,zero_mul] at lim
    obtain ⟨T,hT⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (pow_pos hr 2)))
    refine ⟨max T 0,fun t ht => ?_⟩
    have a := hT t ((le_max_left _ _).trans ht)
    change K * Real.exp (-(c*t)) * ‖y 0-p‖^2 < r^2 at a
    rw [← neg_mul] at a
    rw [dist_eq_norm]
    nlinarith only [hr,(est t ((le_max_right _ _).trans ht)).trans_lt a]
  intro t ht
  have h1 := (lt_div_iff₀ (by positivity : 0 < K+1)).mp (lt_min_iff.mp hy).2
  have h2 : Real.exp (-c*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)
  have h3 := (est t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 hK.le) (sq_nonneg _))
  have h4 : K ≤ (K+1)^2 := by nlinarith
  rw [dist_eq_norm]
  nlinarith only [he,h3,mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y 0-p‖),
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num : (2:ℕ) ≠ 0)]

#print axioms local_trap
theorem stable_of_returns (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R p) (ret : Returns k m E R p) :
    Chemical.Stable k m E R p := by
  have tx := Critical.equilibrium_totals hm p hx.2
  have hat := global_attractor hk hm.le he hr ⟨fun i => (hx.1 i).le,tx⟩
    (local_trap hk hm hx) ret
  have hs : m = 0 → Growth.Y k < R := fun h => (hm.ne' h).elim
  have hu := Critical.uniform hk hm.le he hr hs p hat
  refine ⟨?_,hu,Critical.stable hk hm.le he hr hs p hat hx tx⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

theorem area_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R p)
    (cert : ∀ S, Critical.Core k m E R S → ∀ x ∈ S, Controls Cert.data.ball (Nine.secant k x x)) :
    Chemical.Stable k m E R p := by
  apply stable_of_returns hk hm he hr hx
  intro S hs meet
  by_contra bad
  have nozero : ∀ x ∈ S, velocity k m E R x ≠ 0 := by
    intro x h eq
    have hy := Critical.interior hk he hr hm.le x (hs.totals x h) (hs.nonneg x h)
      (fun e => (hm.ne' e).elim) eq
    exact bad ((Growth.unique_equilibrium hk hm he hr).unique hy hx ▸ h)
  obtain ⟨x,hx',hc⟩ := meet
  refine Set.disjoint_left.mp (core_exclusion (B := basin k m E R p) hs hm nozero (cert S hs)
    (show velocity k m E R p = 0 from funext hx.2) (Critical.equilibrium_totals hm p hx.2)
    ?_) hx' hc
  rintro y ⟨z,hz,lim,d⟩
  exact ⟨z,hz,fun t ht => (d t ht).2.2.continuousAt.continuousWithinAt,lim,
    fun t ht => (d t ht).2⟩

open Priced.Equal (rates)
variable {b I J l : ℝ}

theorem rate_pos (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) :
    ∀ i, 0 < rates b I J l i := by
  intro i
  fin_cases i <;> simp [rates,hb,hi,hj,hl]

/-- Global asymptotic stability from any of the three peak tests.
The supply test includes the bound obtained at maximum complex occupancy. -/
theorem peak_global (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (slow : J ≤ 1/20)
    (test : PeakTest J l m E R ∨ l*(m*E+J*min (min E R) (b*E*R/(I+J+m))) ≤ 2/17)
    (hx : Growth.PositiveSteady (rates b I J l) m E R p) :
    Chemical.Stable (rates b I J l) m E R p := by
  apply area_global (rate_pos hb hi hj hl) hm he hr hx
  intro S hs x h
  have support := of_core hs ⟨x,h⟩
  apply controls hb.le hi.le ⟨hj.le,slow⟩ hl.le _ _ (support.nn x h) (support.nn x h)
  rcases test with a|a
  · exact support.bound hl hm ⟨hj.le,by linarith⟩ a x h
  exact support.sharp hl hm hb.le hj.le (by positivity) a x h

#print axioms area_global
#print axioms peak_global

theorem peak_exists_unique (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 < m) (he : 0 < E) (hr : 0 < R) (slow : J ≤ 1/20)
    (test : PeakTest J l m E R ∨ l*(m*E+J*min (min E R) (b*E*R/(I+J+m))) ≤ 2/17) :
    ∃! p, Growth.PositiveSteady (rates b I J l) m E R p ∧
      Chemical.Stable (rates b I J l) m E R p := by
  obtain ⟨x,hx,hu⟩ := Growth.unique_equilibrium (rate_pos hb hi hj hl) hm he hr
  exact ⟨x,⟨hx,peak_global hb hi hj hl hm he hr slow test hx⟩,fun y hy => hu y hy.1⟩

#print axioms peak_exists_unique

end
end GlobalEnvZ.Area
