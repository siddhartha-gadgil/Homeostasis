import NetSlowCoreBoundaryHexBounds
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

def compound (C A Y : ℝ) (x : Minor) : Minor := ![
  ((-4)+(-1)*C+(-1)*Y)*x 0 + ((-1)*C)*x 1 + ((-1)*C)*x 3 + ((1))*x 4 + ((1)*A)*x 5 + ((-1))*x 6,
  ((1))*x 0 + ((-3)+(-1)*Y)*x 1 + ((-1))*x 4 + ((1)*A)*x 7 + ((-1))*x 8 + ((-1))*x 10,
  ((1))*x 1 + ((-2)+(-1)*A+(-1)*Y)*x 2 + ((1))*x 3 + ((-1))*x 5 + ((-1))*x 7 + ((-1))*x 9 + ((1))*x 10,
  ((1)*A)*x 2 + ((-4)+(-1)*Y)*x 3 + ((-1))*x 6 + ((-1))*x 8 + ((-1)*A)*x 9,
  ((-1)*C)*x 1 + ((-3)+(-1)*C)*x 4 + ((1)*C)*x 8 + ((-1))*x 11,
  ((1)*Y)*x 0 + ((-1)*C)*x 2 + ((1))*x 4 + ((-2)+(-1)*C+(-1)*A)*x 5 + ((1))*x 6 + ((-1)*C)*x 7 + ((1)*C)*x 9 + ((1))*x 11,
  ((-1)*Y)*x 0 + ((-1)*C)*x 3 + ((1)*A)*x 5 + ((-4)+(-1)*C)*x 6 + ((-1)*C)*x 8,
  ((1)*Y)*x 1 + ((1))*x 5 + ((-1)+(-1)*A)*x 7 + ((1))*x 8 + ((1))*x 12 + ((1))*x 13,
  ((-1)*Y)*x 1 + ((1))*x 6 + ((1)*A)*x 7 + ((-3))*x 8 + ((1))*x 14,
  ((-1)*Y)*x 2 + ((-1)*Y)*x 3 + ((1))*x 8 + ((-2)+(-1)*A)*x 9 + ((-1))*x 14,
  ((-1))*x 0 + ((-1))*x 1 + ((-3)+(-1)*Y)*x 10 + ((-1))*x 11 + ((-1))*x 12 + ((-1)*A)*x 13 + ((1))*x 14,
  ((-1))*x 4 + ((-1)*C)*x 10 + ((-3)+(-1)*C)*x 11 + ((-1)*C)*x 12 + ((-1)*C)*x 14,
  ((1))*x 4 + ((1))*x 11 + ((-2))*x 12,
  ((1))*x 5 + ((1))*x 7 + ((-1)*Y)*x 10 + ((1))*x 12 + ((-1)+(-1)*A)*x 13 + ((1))*x 14,
  ((1))*x 6 + ((1))*x 8 + ((1)*Y)*x 10 + ((1)*A)*x 13 + ((-3))*x 14]

def penalty (i : Fin 3) (x : Minor) : ℝ := ![
  5*(q 1 x-q 0 x)+3*(q 2 x-q 0 x),
  q 0 x-q 1 x+(q 2 x-q 1 x),
  3*(q 0 x-q 2 x)+6*(q 1 x-q 2 x)] i

def residual (C A Y : ℝ) (i : Fin 3) (x : Minor) : ℝ :=
  penalty i x - 20*bil i x (compound C A Y x)

theorem penalty_le {i : Fin 3} {x : Minor} (h : ∀ j, q j x ≤ q i x) :
    penalty i x ≤ 0 := by
  fin_cases i <;> simp [penalty] at h ⊢ <;> linarith only [h 0,h 1,h 2]

end Hex
end Rim
#print axioms Rim.Hex.penalty_le
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
