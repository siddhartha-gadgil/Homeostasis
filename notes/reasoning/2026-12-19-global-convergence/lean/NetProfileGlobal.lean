import NetProfileRow
import NetProfileExample
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

local notation "Obs" => C(pool E R,ℝ)

theorem stable (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {e : ℝ} (cap : k 10/m ≤ 2*e)
    {b : Weights} (h : test p R e b) : Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R p phos
  let f := energy k m E R p phos + chargeC k p • energy k m E R p (pick 5) +
    chargeH k p m e • energy k m E R p (pick 7) + (m/2) • (P*P) +
    priceX b k m • energy k m E R p stock + priceY b k m • energy k m E R p mid +
    b.u • energy k m E R p total
  have r : avg μ f ≤ avg μ 0 := below fun x => row hk hm hr hp cap h x.property
  unfold f at r
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at r
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right r (half_pos hm))

theorem sample_global (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m 22 800 sample) (cap : k 10 ≤ 80*m) :
    Robust.good (k,m,22,800) :=
  stable hk hm (by norm_num) (by norm_num) hp
    ((div_le_iff₀ hm).mpr (by linarith only [cap])) corners

#print axioms stable
#print axioms sample_global
end Profile
end
end GlobalEnvZ.Crossing.Net
