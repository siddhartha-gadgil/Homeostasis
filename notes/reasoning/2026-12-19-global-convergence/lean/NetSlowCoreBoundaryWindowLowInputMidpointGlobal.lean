import NetSlowCoreBoundaryWindowLowInputMidpointHigh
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


theorem midpoint_either (w : Residence k P T) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R)
    (unit : 8 ≤ H) (delay : 16 ≤ H*P*k 10)
    (slow : 100*magnify k*(T+1/k 10)*(2+H)*SlowCore.speed k E R ≤ 1)
    (small : 16*magnify k*k 8*P*((2+H)*SlowCore.speed k E R*E) ≤ k 9+k 10 ∨
      16*magnify k*k 8*(P+max (4*(P+1/k 10)) (16*(1/k 10)))*SlowCore.capacity k E R ≤ k 9+k 10) :
    Cut.ClassGlobal k m E R := by
  have hk := w.pos
  have hn := speed_pos hk he hr
  have gp := one_pos.trans_le (magnify_one hk)
  have ot := one_div_pos.mpr (hk 10)
  have tp := add_pos w.pt ot
  have ph : 0 < H := by linarith only [unit]
  have l : 1000*magnify k*(T+1/k 10)*SlowCore.speed k E R ≤ 1 := by
    linarith only [slow,mul_le_mul_of_nonneg_right unit (mul_pos (mul_pos gp tp) hn).le]
  rcases le_total m (H*SlowCore.speed k E R) with mild|high
  · apply midpoint_local (P:=P) (T:=T) _ hy
    refine ⟨w,he,hr,hm,l,?_,?_⟩
    · linarith only [slow,mul_le_mul_of_nonneg_left mild (mul_pos gp tp).le,
        mul_pos (mul_pos gp tp) hn,mul_pos (mul_pos gp tp) (mul_pos ph hn)]
    rcases small with small|small
    swap
    · exact .inr small
    left
    linarith only [small,mul_le_mul_of_nonneg_left mild
      (mul_pos (mul_pos gp (hk 8)) (mul_pos w.pp he)).le]
  have p := (mul_pos ph hn).trans_le high
  have t : 100*T*H*SlowCore.speed k E R ≤ 1 := by
    linarith only [slow,mul_le_mul_of_nonneg_left (magnify_one hk)
      (mul_pos (mul_pos w.pt ph) hn).le,mul_pos (mul_pos gp tp) hn,
      mul_pos (mul_pos gp ot) (mul_pos ph hn)]
  exact directed_global hk he hr p ((mul_le_mul_of_nonneg_right unit hn.le).trans high)
    (.inl (midpoint_high w p hn l t delay high))

theorem midpoint_all (w : Residence k P T) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R)
    (unit : 8 ≤ H) (delay : 16 ≤ H*P*k 10)
    (slow : 100*magnify k*(T+1/k 10)*(2+H)*SlowCore.speed k E R ≤ 1)
    (small : 16*magnify k*k 8*P*((2+H)*SlowCore.speed k E R*E) ≤ k 9+k 10) :
    Cut.ClassGlobal k m E R := by
  exact midpoint_either w hm he hr hy unit delay slow (.inl small)

def occupancyScale (k : Nine.Rates) := 2+max 8 (16/(holdTime k*k 10))

theorem midpoint_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (slow : 100*magnify k*(transit k+1/k 10)*occupancyScale k*SlowCore.speed k E R ≤ 1)
    (small : 16*magnify k*k 8*holdTime k*(occupancyScale k*SlowCore.speed k E R*E) ≤ k 9+k 10) :
    Cut.ClassGlobal k m E R := by
  have w := residence_read hk
  apply midpoint_all w hm he hr hy (le_max_left 8 (16/(holdTime k*k 10))) _ slow small
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos w.pp (hk 10))).mp (le_max_right _ _)
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
