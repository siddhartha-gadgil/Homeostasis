import NetSlowCoreBoundaryWindowLowInputFluxRead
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

theorem full_sensor (w : Rest k m E R P T L M S v) (he : 0 < E)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) : |six (u-v) i| ≤ 20*T*L := by
  have p := mul_nonneg w.pt.le w.ln
  have lim (c : ℝ) (side : c = 1 ∨ c = -1) : c*six (u-v) i ≤ 20*T*L := by
    rcases le_total (8*(P*L)) (v 0) with big|small
    · have b : c*six (u-v) i ≤ 2*T*L := rest_large w big side hu i hi
      linarith only [b,p]
    obtain ⟨z,hz,e,n,a,g⟩ := rest_span w side
    have b : c*six (u-v) i ≤ c*(z 7-v 7)+T*L := g u hu i hi
    have l := mul_le_mul_of_nonneg_right w.bounds.1 w.ln
    have nz := w.core.nonneg _ hz
    rcases side with rfl|rfl
    swap
    · linarith only [b,nz 7,w.occ,small,l,p]
    rcases le_total (Growth.Y k) (z 6) with high|low
    · linarith only [b,w.hp.1 7,full_flux_read w he hw small hz high,p]
    have d : z 0 ≤ 9*(T*L) := by linarith only [a z hz,small,l]
    have j := add_pos (w.pos 9) (w.pos 10)
    have t : z 7-v 7 ≤ T*L := by
      apply le_of_mul_le_mul_left _ j
      linarith only [e,mul_nonneg w.hm n,
        mul_le_mul_of_nonneg_left low (mul_nonneg (w.pos 8).le (nz 0)),
        mul_le_mul_of_nonneg_right (clock_target w.toClock) (nz 0),
        mul_le_mul_of_nonneg_left d j.le,mul_nonneg j.le p,
        mul_pos (mul_pos (w.pos 8) (w.hp.1 0)) (w.hp.1 6)]
    linarith only [t,b,p]
  rw [abs_le]
  constructor <;> linarith only [lim 1 (.inl rfl),lim (-1) (.inr rfl)]

theorem flux_shape (w : Rest k m E R P T L M S v) (he : 0 < E) (hm : 0 < m)
    (_fac : Cut.factor k ≤ 3) (hu : u ∈ S) : |mobile (u-v)| ≤ 20*T*L := by
  exact full_sensor w he (by intro e; exact (hm.ne' e).elim) hu 3 (by decide)
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.flux_shape
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
