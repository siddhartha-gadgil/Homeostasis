import NetSlowCoreBoundaryWindowLowInputMidpointRead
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

set_option maxHeartbeats 1400000 in
theorem midpoint_transfer (w : Readout k m E R M a b S v) (hm : 0 < m)
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M) (hz : x ∈ S)
    (e : vel k m E R x v 5 = 0) :
    (k 6+k 7+k 5*x 4)*|(x-v) 5| ≤ k 5*x 4*|mobile (x-v)|+k 5*v 3*M := by
  have h : (k 6+k 7+k 5*v 3+m+k 5*x 4)*(x-v) 5 =
      -(k 5*x 4)*mobile (x-v)-(k 5*v 3)*((x-v) 6+(x-v) 7) := by
    have l := readout_split w hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at l ⊢
    linarith only [l,e]
  have g := add_pos (w.hk 6) (w.hk 7)
  have p := mul_pos (w.hk 5) (w.hp.1 3)
  have n := mul_nonneg (w.hk 5).le (w.core.nonneg _ hz 4)
  have pos := add_pos_of_pos_of_nonneg (add_pos (add_pos g p) hm) n
  have t := (congrArg abs h).le.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos pos,abs_mul,abs_neg,abs_of_nonneg n,abs_mul,abs_of_pos p] at t
  have out : |(x-v) 6+(x-v) 7| ≤ M := by
    have y := bd x hz
    unfold mag5 SlowCore.size at y
    apply (abs_add_le _ _).trans
    linarith only [y,abs_nonneg ((x-v) 0),abs_nonneg ((x-v) 1),abs_nonneg ((x-v) 2)]
  linarith only [t,mul_le_mul_of_nonneg_left out p.le,
    mul_nonneg (add_pos p hm).le (abs_nonneg ((x-v) 5))]

set_option maxHeartbeats 1800000 in
theorem excursion_cross {t : ℝ} (w : Excursion k m E R P T (k 7*|(x-v) 5|) S v)
    (hr : 0 < R) (hm : 0 < m)
    (pt : 0 < t) (sensor : ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 →
      |six (z-v) i| ≤ 5*(t*(k 7*|(x-v) 5|)))
    (r : Readout k m E R M a b S v) (bd : ∀ z ∈ S, mag5 (z-v) ≤ M)
    (limit : 205*t*k 7*k 5*R ≤ k 6+k 7)
    (hx : x ∈ S) (e : vel k m E R x v 5 = 0) (hu : u ∈ S) :
    R*|mobile (u-v)| ≤ v 3*M/40 := by
  let C := |(x-v) 5|
  have cn : 0 ≤ C := abs_nonneg _
  have h := midpoint_transfer r hm bd hx e
  have f : |mobile (x-v)| ≤ 5*(t*(k 7*C)) :=
    sensor x hx 3 (by decide)
  have g : |mobile (u-v)| ≤ 5*(t*(k 7*C)) :=
    sensor u hu 3 (by decide)
  have n := w.core.nonneg _ hx
  have tr : x 4+x 5+x 6+x 7 = R := congrFun (w.core.totals _ hx) 1
  have lo : x 4 ≤ R := by linarith only [tr,n 5,n 6,n 7]
  apply le_of_mul_le_mul_left _ (w.pos 5)
  change (k 6+k 7+k 5*x 4)*C ≤ _ at h
  change 205*t*k 7*k 5*R ≤ _ at limit
  linarith only [h,mul_le_mul_of_nonneg_right limit cn,
    mul_le_mul_of_nonneg_left g (mul_pos (w.pos 5) hr).le,
    mul_le_mul_of_nonneg_left f (mul_nonneg (w.pos 5).le (n 4)),
    mul_nonneg (mul_nonneg (w.pos 5).le (n 4)) cn,
    mul_le_mul_of_nonneg_right lo (mul_nonneg (mul_pos (mul_pos pt (w.pos 7)) (w.pos 5)).le cn)]

theorem midpoint_cross (w : Midpoint k m E R P T (k 7*|(x-v) 5|) S v)
    (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (r : Readout k m E R M a b S v) (bd : ∀ z ∈ S, mag5 (z-v) ≤ M)
    (limit : 205*(T+1/k 10)*k 7*k 5*R ≤ k 6+k 7)
    (hx : x ∈ S) (e : vel k m E R x v 5 = 0) (hu : u ∈ S) :
    R*|mobile (u-v)| ≤ v 3*M/40 := by
  exact excursion_cross w.toExcursion hr hm (add_pos w.pt (one_div_pos.mpr (w.pos 10)))
    (fun _ hz => midpoint_sensor w he (by intro j; exact (hm.ne' j).elim) hz) r bd limit hx e hu
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_cross
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
