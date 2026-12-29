import NetSlowCoreBoundaryWindowLowInputRestLoad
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

theorem rest_bound (w : Rest k m E R P T L M S v) (hu : u ∈ S) (i : Fin 6) (hi : i ≤ 3) :
    |six (u-v) i| ≤ M/40 := by
  have a (c : ℝ) (side : c = 1 ∨ c = -1) : c*six (u-v) i ≤ M/40 := by
    rcases le_total (8*(P*L)) (v 0) with big|small
    · linarith only [rest_large w big side hu i hi,w.slow,w.mn]
    obtain ⟨z,hz,_,_,_,b⟩ := rest_span w side
    have l : c*(z 7-v 7) ≤ M/50 := by
      rcases side with rfl|rfl <;>
        linarith only [rest_load w small hz,rest_load w small w.hv,w.core.nonneg _ hz 7,w.hp.1 7]
    linarith only [b u hu i hi,l,w.slow,w.mn]
  rw [abs_le]
  constructor <;> linarith only [a 1 (.inl rfl),a (-1) (.inr rfl)]

theorem rest_core (w : Clock k P T) (hs : Core k 0 E R S)
    (hp : Growth.PositiveSteady k 0 E R v) (tp : envzCons v = ![E,R])
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M) (mn : 0 ≤ M)
    (slow : 1000*T*SlowCore.speed k E R ≤ 1) (he : 0 < E) (hr : 0 < R) :
    Rest k 0 E R P T (SlowCore.speed k E R*M) M (insert v S) v := by
  have h := core_with hs hp tp
  have b (z) (hz : z ∈ insert v S) : mag5 (z-v) ≤ M := by
    rcases hz with rfl|hz
    · simpa [mag5,SlowCore.size] using mn
    exact bd z hz
  obtain ⟨_,l,o,g⟩ := rest_gain w hp he le_rfl (by norm_num) (by simpa using (w.pos 0).le)
  refine ⟨w,h,hp,mem_insert v S,mul_nonneg (speed_pos w.pos he hr).le mn,mn,
    by linarith only [mul_le_mul_of_nonneg_right slow mn],?_,?_,le_rfl,l,o,g⟩
  · intro z hz
    rw [abs_mul,abs_of_pos (w.pos 7)]
    exact c_peak w.pos le_rfl h hp tp b hz
  intro z hz
  have t := b z hz
  unfold mag5 SlowCore.size at t
  have f : 1/k 10 ≤ T/1000 := by linarith only [w.bounds.1,w.bounds.2]
  apply le_trans _ (show (1/k 10)*M ≤ T*M/1000 by linarith only [mul_le_mul_of_nonneg_right f mn])
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr (w.pos 10)).le
  change |(z-v) 6| ≤ M
  linarith only [t,abs_nonneg ((z-v) 0),abs_nonneg ((z-v) 1),
    abs_nonneg ((z-v) 2),abs_nonneg ((z-v) 7)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.rest_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
