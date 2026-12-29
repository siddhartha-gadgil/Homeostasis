import NetSlowCoreBoundaryWindowLowInputMidpointError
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


set_option maxHeartbeats 1600000 in
theorem midpoint_peak (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S) (hu : u ∈ S)
    (cap : v 6 ≤ Growth.Y k) (side : c = 1 ∨ c = -1)
    (hit : c*(u 6-v 6) = U) (big : 8*(magnify k*d) < U)
    (bd : ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 → |six (z-v) i| ≤ d)
    (flux : ∀ z ∈ S, |k 7*(z-v) 5| ≤ L) :
    U ≤ 2*Growth.Y k ∧ k 8*β k*v 0*U ≤ 2*L := by
  let p := min ((u 6+v 6)/2) (Growth.Y k)
  have pn := le_min (show 0 ≤ (u 6+v 6)/2 by linarith only [hs.nonneg _ hu 6,hp.1 6])
    (Growth.Y_pos hk).le
  let a := p/Growth.Y k
  have wa : a ∈ Icc (0:ℝ) 1 := ⟨div_nonneg pn (Growth.Y_pos hk).le,
    (div_le_one (Growth.Y_pos hk)).mpr (min_le_right _ _)⟩
  have ha : a*Growth.Y k = p := div_mul_cancel₀ _ (Growth.Y_pos hk).ne'
  obtain ⟨z,hz,e,l⟩ := signed_read hs hu v a 0 side
  have dn : 0 ≤ d := (abs_nonneg _).trans (bd u hu 0 (by decide))
  have n := mul_nonneg (one_pos.trans_le (magnify_one hk)).le dn
  have low (x) (hx : x ∈ S) : |c*dev k a 0 v x-c*(x 6-v 6)| ≤ magnify k*d := by
    rw [← mul_sub,abs_mul,show |c| = 1 by rcases side with rfl|rfl <;> norm_num,one_mul]
    exact midpoint_error hk hs hv hx wa (bd x hx)
  have pm := mul_pos hm (show 0 < c*dev k a 0 v z by
    linarith only [n,big,hit,l u hu,abs_le.mp (low u hu)])
  have out : U/2 < c*(z 6-v 6) := by
    linarith only [big,hit,l u hu,abs_le.mp (low u hu),abs_le.mp (low z hz)]
  have pp : 0 ≤ c*(p-v 6) ∧ c*(p-v 6) ≤ U/2 := by
    unfold p
    rcases side with hc|hc <;> rw [hc] at hit ⊢ <;>
      rcases le_total ((u 6+v 6)/2) (Growth.Y k) with h|h
    all_goals first | rw [min_eq_left h] | rw [min_eq_right h]
    all_goals constructor <;> linarith only [h,hit,cap,n,big]
  have py := mul_nonneg (mul_nonneg (Critical.coeff hk).2.2.2.le (hs.nonneg _ hz 0))
    (show 0 ≤ c*(z 6-p) by linarith only [out,pp.2])
  have pv := mul_pos (Critical.coeff hk).2.2.2 (hp.1 0)
  rw [offset_rate hk hp ha] at e
  have r : k 8*β k*v 0*(c*(p-v 6)) < (1-a)*(c*(k 7*(z 5-v 5))) := by
    linarith only [pm,py,congrArg (fun y => c*y) e]
  have lt : p < Growth.Y k := by
    by_contra! h
    have eq : a = 1 := le_antisymm wa.2 ((one_le_div (Growth.Y_pos hk)).mpr h)
    rw [eq] at r
    linarith only [r,mul_nonneg pv.le pp.1]
  have mid : p = (u 6+v 6)/2 := min_eq_left (by
    by_contra! gt
    unfold p at lt
    rw [min_eq_right gt.le] at lt
    exact lt.false)
  have f : c*(k 7*(z 5-v 5)) ≤ L := by
    have t := flux z hz
    simp only [Pi.sub_apply] at t
    rcases side with rfl|rfl <;> linarith only [abs_le.mp t]
  have ln := (abs_nonneg _).trans (flux z hz)
  have q : c*(p-v 6) = U/2 := by rw [mid]; linarith only [hit]
  constructor
  · rcases side with hc|hc <;> rw [hc] at hit <;>
      linarith only [mid,lt,hit,hs.nonneg _ hu 6,hp.1 6]
  rw [q] at r
  linarith only [r,mul_le_mul_of_nonneg_left f (sub_nonneg.mpr wa.2),mul_nonneg wa.1 ln]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
