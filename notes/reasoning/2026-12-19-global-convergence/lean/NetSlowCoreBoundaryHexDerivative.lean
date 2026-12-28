import NetSlowCoreBoundaryHexFlow
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
namespace Hex

def mixed (u w : Pair) :=
  wedge (coord w.1) (coord u.2) + wedge (coord u.1) (coord w.2)

theorem expand (u w : Pair) (t : ℝ) :
    minors (u+t • w) = minors u + t • mixed u w + t^2 • minors w := by
  simp only [minors,mixed,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,coord_line]
  ext j
  fin_cases j <;> simp [wedge,smul_eq_mul] <;> ring

theorem minor_deriv (u w : Pair) :
    HasDerivAt (fun t : ℝ => minors (u+t • w)) (mixed u w) 0 := by
  simp_rw [expand]
  have a := hasDerivAt_id' (0:ℝ)
  simpa using! (((a.smul_const (mixed u w)).const_add (minors u)).add
    ((a.pow 2).smul_const (minors w)))

theorem weight_rate (u w : Pair) (i : Fin 3) :
    fderiv ℝ (weight i) u w = 2*bil i (minors u) (mixed u w) := by
  have e := ((q_smooth i).differentiable one_ne_zero (minors u)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (minor_deriv u w) (by simp)
  rw [q_rate] at e
  exact (directional (weights i) u w).unique e

theorem contract {C A Y : ℝ} (b K : ℝ) (hc : C ∈ Icc 2 4)
    (ha : A = 0 ∨ A = 2) (hy : Y = 0 ∨ Y = 11) :
    Envelope.contracts weight (slow (Wide.rates C b K) A Y) := by
  intro u hu i mx
  have n := minors_ne hu
  refine ⟨(q_pos n).trans_le (mx 0),?_⟩
  rw [weight_rate,mixed,evolution C b K A Y hu]
  exact decrease hc ha hy n mx

end Hex
end Rim
#print axioms Rim.Hex.contract
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
