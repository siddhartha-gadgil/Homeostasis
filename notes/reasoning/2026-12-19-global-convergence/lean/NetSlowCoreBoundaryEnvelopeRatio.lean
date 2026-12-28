import NetSlowCoreBoundaryWideGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
namespace Envelope
variable {ι : Type} [Fintype ι]

theorem fade {w v d : ℕ → ℝ} {n : ℕ → ℕ} {a b c ε : ℝ}
    (nw : ∀ j, 0 ≤ w j) (nv : ∀ j, 0 ≤ v j) (tn : Tendsto n atTop atTop)
    (tw : Tendsto w atTop (𝓝 a)) (tv : Tendsto v atTop (𝓝 b))
    (td : Tendsto d atTop (𝓝 c)) (pb : 0 < b)
    (gap : a < b ∨ c < 0) (pe : 0 < ε) :
    ∀ᶠ j in atTop, w j ^ n j * d j ≤ v j ^ n j * ε := by
  rcases gap with h|h
  · obtain ⟨r,hr,lt⟩ := exists_between ((div_lt_one pb).mpr h)
    have pr : 0 < r := (div_nonneg (ge_of_tendsto tw (Eventually.of_forall nw)) pb.le).trans_lt hr
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one pr.le lt).comp tn
    have t : Tendsto (fun j => r ^ n j * |d j|) atTop (𝓝 0) := by
      simpa using lim.mul td.abs
    filter_upwards [t.eventually (gt_mem_nhds pe),
      (tw.div tv pb.ne').eventually (gt_mem_nhds hr),tv.eventually (lt_mem_nhds pb)] with j uj hj pj
    have e := pow_le_pow_left₀ (nw j) ((div_lt_iff₀ pj).mp hj).le (n j)
    rw [mul_pow] at e
    calc
      _ ≤ r ^ n j * v j ^ n j * |d j| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (nw j) _)).trans
          (mul_le_mul_of_nonneg_right e (abs_nonneg _))
      _ = v j ^ n j * (r ^ n j * |d j|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left uj.le (by positivity)
  filter_upwards [td.eventually (gt_mem_nhds h)] with j hj
  exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (nw j) _) hj.le).trans
    (mul_nonneg (pow_nonneg (nv j) _) pe.le)

end Envelope
end Rim
#print axioms Rim.Envelope.fade
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
