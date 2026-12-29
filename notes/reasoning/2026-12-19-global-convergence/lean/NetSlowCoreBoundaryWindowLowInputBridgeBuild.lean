import NetSlowCoreBoundaryWindowLowInputBridgeCore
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

open AllCapture
variable {ε U c T P : ℝ}

theorem bridge_build (w : TransferWindow k E R H P T) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (bd : ∀ z ∈ S, mag5 (z-v) ≤ M) (mp : 0 < M) :
    ∃ a b, Bridge k m E R M a b S v := by
  obtain ⟨small,pool⟩ := bridge_rates w hm mild hp tp
  have hk := w.pos
  have n := hp.1
  have be : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  have cap : v 6 ≤ Growth.Y k := by
    by_contra! gt
    have drift := Critical.drift (m := m) (E := E) (R := R) hk v
    rw [show velocity k m E R v = 0 from funext hp.2,
      show Critical.W k 0 = 0 by simp [Critical.W]] at drift
    have high : E+R ≤ Critical.W k v := by
      by_contra! lt
      have p := mul_pos (mul_pos (Critical.coeff hk).2.2.2 (n 0)) (sub_pos.mpr gt)
      linarith only [p,drift,mul_nonneg hm.le (sub_pos.mpr lt).le]
    have tr : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
    unfold Critical.W at high
    unfold mobile at small
    linarith only [high,tr,small,n 1,n 2,n 6,n 7,
      mul_le_mul_of_nonneg_right tau (n 2).le,mul_le_mul_of_nonneg_right be (n 7).le,
      mul_le_mul_of_nonneg_right w.ratio_le (add_pos (n 0) (n 7)).le]
  let a := v 6/Growth.Y k
  have ap : 0 ≤ a := (div_pos (n 6) (Growth.Y_pos hk)).le
  have al : a ≤ 1 := (div_le_one (Growth.Y_pos hk)).mpr cap
  let b := (1-a)*k 7/(k 6+k 7+k 5*v 3)
  have p := add_pos (add_pos (hk 6) (hk 7)) (mul_pos (hk 5) (n 3))
  have bn : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr al) (hk 7).le) p.le
  have bu : b ≤ 1 := (div_le_one p).mpr (by
    linarith only [mul_nonneg ap (hk 7).le,hk 6,mul_pos (hk 5) (n 3)])
  have r := bridge_core w hm mild hs hp tp bd mp.le
  have g (z) (hz : z ∈ S) := rest_bound r (mem_insert_of_mem v hz)
  have ph := one_pos.trans_le w.unit
  refine ⟨a,b,hk,hm,hs,hp,tp,mp,⟨ap,al⟩,div_mul_cancel₀ _ (Growth.Y_pos hk).ne',
    ⟨bn,bu⟩,div_mul_cancel₀ _ p.ne',?_,bd,?_,?_⟩
  · left
    unfold Cut.factor
    linarith only [w.ratio_le,be]
  · intro z hz i hi
    apply (g z hz i hi).trans
    exact div_le_div_of_nonneg_right (div_le_self mp.le w.unit) (by norm_num)
  intro z hz
  rcases pool with pool|test
  swap
  · have fac : Cut.factor k ≤ 3 := by
      unfold Cut.factor
      linarith only [w.ratio_le,be]
    have full (x) (hx : x ∈ insert v S) : mag5 (x-v) ≤ M := by
      rcases hx with rfl|hx
      · simpa [mag5,SlowCore.size] using mp.le
      exact bd x hx
    exact flux_cross r w.he w.hr hm fac full (fun _ hx => flux_room r w.he hm fac test hx)
      (mem_insert_of_mem v hz)
  have lim : |mobile (z-v)| ≤ M/H/40 := g z hz 3 (by decide)
  apply (mul_le_mul_of_nonneg_left lim w.hr.le).trans
  field_simp
  exact pool
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.bridge_build
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
