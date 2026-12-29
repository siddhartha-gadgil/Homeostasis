import NetSlowCoreBoundaryWindowLowInputUniform
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

variable {r T σ q : ℝ}

theorem stock_floor (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (n : ∀ i, 0 ≤ x i) (tr : x 4+x 5+x 6+x 7 = R)
    (adp : m = 0 → 0 < x 0) (eq : Critical.W k (velocity k m E R x) = 0) :
    R-Growth.Y k ≤ Critical.W k x := by
  obtain ⟨a,t,b,j⟩ := Critical.coeff hk
  by_contra! low
  have high : Growth.Y k < x 6 := by
    unfold Critical.W at low
    linarith only [low,tr,n 0,n 1,mul_nonneg a.le (add_nonneg (n 0) (n 7)),
      mul_nonneg t.le (n 2),mul_nonneg b.le (n 7)]
  rw [Critical.drift hk] at eq
  rcases hm.eq_or_lt with e|p
  · rw [← e] at eq
    linarith only [eq,mul_pos (mul_pos j (adp e.symm)) (sub_pos.mpr high)]
  have s : 0 < E+R-Critical.W k x := by linarith only [he,low,Growth.Y_pos hk]
  linarith only [eq,mul_pos p s,mul_nonneg (mul_nonneg j.le (n 0)) (sub_pos.mpr high).le]

theorem reserve_of_stock (hk : ∀ i, 0 < k i) (small : ratio k ≤ 1)
    (n : ∀ i, 0 ≤ x i) (te : x 0+x 1+x 2+x 3+x 5+x 7 = E)
    (h : R-Growth.Y k ≤ Critical.W k x) : R-Growth.Y k-3*E ≤ x 4 := by
  have t : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
  have b : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  unfold Critical.W at h
  linarith only [h,te,n 0,n 1,n 2,n 3,n 5,mul_le_mul_of_nonneg_right t (n 2),
    mul_le_mul_of_nonneg_right b (n 7),mul_le_mul_of_nonneg_right small (add_nonneg (n 0) (n 7))]

theorem sensor_reserve (d : Assumptions k m E R η S v) (hu : u ∈ S) :
    R-Growth.Y k-3*E ≤ u 4 ∧ R-Growth.Y k-3*E ≤ v 4 := by
  have small : ratio k ≤ 1 := by linarith [d.load,d.small]
  constructor
  · obtain ⟨z,hz,mx⟩ := d.core.compact.exists_isMinOn ⟨u,hu⟩ (continuous_W k).continuousOn
    obtain ⟨f,hf,mem,df⟩ := d.core.lift _ hz
    have loc : IsLocalMin (fun t => Critical.W k (f t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hf]
      exact mx (mem t)
    have eq := loc.hasDerivAt_eq_zero (W_deriv f _ 0 (hasDerivAt_pi.mp (df 0)))
    rw [hf] at eq
    apply reserve_of_stock d.hk small (d.core.nonneg _ hu) (congrFun (d.core.totals _ hu) 0)
    apply le_trans _ (mx hu)
    apply stock_floor d.hk d.hm d.he (d.core.nonneg _ hz) (congrFun (d.core.totals _ hz) 1) _ eq
    intro e
    subst m
    exact Core.adp d.hk d.he d.core z hz (d.stock rfl z hz)
  have n (i) := (d.ref.hp.1 i).le
  apply reserve_of_stock d.hk small n (congrFun d.ref.tv 0)
  apply stock_floor d.hk d.hm d.he n (congrFun d.ref.tv 1) (fun _ => d.ref.hp.1 0)
  change Critical.W k (velocity k m E R v) = 0
  rw [show velocity k m E R v = 0 from funext d.ref.hp.2]
  simp [Critical.W]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.sensor_reserve
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
