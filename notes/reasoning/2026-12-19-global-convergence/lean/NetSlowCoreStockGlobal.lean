import NetSlowCoreStockFloor
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}

theorem stock_at_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (sp : speed k E R ≤ s) (pl : 0 < l) (pb : 0 < B) (low : l ≤ k 8*v 0) (high : k 8*v 0 ≤ B)
    (growth : m ≤ B) (ref : l ≤ k 8*v 6)
    (top : k 8*stockAt k m E s v ≤ B)
    (supply : 4*B*l ≤ k 8*(k 7*v 5-s*stockAt k m E s v))
    (small : k 8*(s*stockAt k m E s v) ≤ k 10*l)
    (slow : speed k E R < bandCut k l B) : Cut.ClassGlobal k m E R := by
  apply band_global hk he hr hm hy hv eq pl pb slow
  intro S hs hw u hu
  have cap (z) (hz : z ∈ S) := stock_bound hk he hm hr sp hv eq hs hw hz
  have free (z) (hz : z ∈ S) := stock_free hk hm he hr sp pb hv eq hs hz cap top growth supply
  refine ⟨low,high,growth,by linarith only [free u hu,pl],?_,
    stock_shift hk hm he hr sp hv eq hs hu cap free ref small⟩
  apply le_trans _ top
  apply mul_le_mul_of_nonneg_left _ (hk 8).le
  apply le_trans _ (cap u hu)
  have n := hs.nonneg u hu
  unfold stock mobile
  linarith only [n 0,n 1,n 2,n 7]

theorem stock_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (pl : 0 < l) (pb : 0 < B) (low : l ≤ k 8*v 0) (high : k 8*v 0 ≤ B)
    (growth : m ≤ B) (ref : l ≤ k 8*v 6)
    (top : k 8*stockCap k m E v ≤ B)
    (supply : 4*B*l ≤ k 8*(k 7*(v 5-stockCap k m E v)))
    (small : k 8*(k 7*stockCap k m E v) ≤ k 10*l)
    (slow : speed k E R < bandCut k l B) : Cut.ClassGlobal k m E R := by
  rw [mul_sub] at supply
  exact stock_at_global hk he hr hm hy hv eq (min_le_left _ _) pl pb low high growth ref top
    supply small slow

#print axioms stock_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
