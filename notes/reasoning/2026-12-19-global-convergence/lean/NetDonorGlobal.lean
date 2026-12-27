import NetDonorRow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem donor_on (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    (covers : ∀ (μ : Measure (pool E R)), IsProbabilityMeasure μ → Stationary k m μ →
      ∀ x ∈ μ.support, DonorVertex a m b (x.val 4) (x.val 6)) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R p phos
  let f := energy k m E R p phos + a.c • energy k m E R p (total+pick 5) +
    a.h • energy k m E R p (pick 7) + (m/2) • (P*P) +
    b.x • energy k m E R p stock + b.y • energy k m E R p mid + b.u • energy k m E R p total
  have h : avg μ f ≤ avg μ 0 := by
    let := isCompact_iff_compactSpace.mp (pool_compact E R)
    change (∫ x, f x ∂μ) ≤ ∫ x, (0 : Obs) x ∂μ
    apply integral_mono_ae (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_zero _ _ _)
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    let z := x.val-p
    let v := velocity k m E R x.val
    have q := covers μ pr station x hx (X z) (Y z) (U z) (U z+z 5) (z 7)
    exact (le_add_of_nonneg_right q).trans (donor_row hm hp a b x.property)
  unfold f at h
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at h
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right h (half_pos hm))


theorem donor_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    {B : ℝ} (pb : 0 < B) (cap : (1+m/k 7)*E ≤ m*cycle k*B)
    (low : DonorVertex a m b (R-B) 0) (high : DonorVertex a m b (R-B) B) :
    Robust.good (k,m,E,R) := by
  apply donor_on hk hm he hr hp a b
  intro μ pr station x hx
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  have pc : 0 < cycle k := by
    have := hk 2
    have := hk 3
    have := hk 4
    have := hk 7
    unfold cycle; positivity
  have h := le_of_mul_le_mul_left ((reserve station hk hm hx).trans cap) (mul_pos hm pc)
  exact donor_nonneg hk pb (show R-B ≤ x.val 4 by linarith only [h]) (nn 6)
    (by linarith only [rx,h,nn 5,nn 7]) low high

#print axioms donor_on
#print axioms donor_global
end
end GlobalEnvZ.Crossing.Net
