import NetSlowCoreBoundaryEnvelopeAll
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

abbrev Minor := Fin 15 → ℝ
abbrev Column := Fin 5 → ℝ

def back (x y : Minor) : ℝ :=
  x 0 * ((80)*y 0 + (103)*y 1 + (20)*y 2 + (-25)*y 3 + (9)*y 4 + (16)*y 5 + (-35)*y 6 + (20)*y 7 + (-36)*y 8 + (-14)*y 9) +
  x 1 * ((103)*y 0 + (199)*y 1 + (41)*y 2 + (-36)*y 3 + (-8)*y 4 + (16)*y 5 + (-42)*y 6 + (39)*y 7 + (-74)*y 8 + (-18)*y 9) +
  x 2 * ((20)*y 0 + (41)*y 1 + (46)*y 2 + (20)*y 3 + (-1)*y 4 + (12)*y 5 + (-4)*y 6 + (13)*y 7 + (-14)*y 8 + (-32)*y 9) +
  x 3 * ((-25)*y 0 + (-36)*y 1 + (20)*y 2 + (96)*y 3 + (9)*y 5 + (7)*y 6 + (13)*y 7 + (5)*y 8 + (-23)*y 9) +
  x 4 * ((9)*y 0 + (-8)*y 1 + (-1)*y 2 + (15)*y 4 + (7)*y 5 + (-4)*y 6 + (-1)*y 7 + (1)*y 8 + (-3)*y 9) +
  x 5 * ((16)*y 0 + (16)*y 1 + (12)*y 2 + (9)*y 3 + (7)*y 4 + (23)*y 5 + (-2)*y 6 + (20)*y 7 + (-7)*y 8 + (-11)*y 9) +
  x 6 * ((-35)*y 0 + (-42)*y 1 + (-4)*y 2 + (7)*y 3 + (-4)*y 4 + (-2)*y 5 + (26)*y 6 + (-8)*y 7 + (22)*y 8 + (8)*y 9) +
  x 7 * ((20)*y 0 + (39)*y 1 + (13)*y 2 + (13)*y 3 + (-1)*y 4 + (20)*y 5 + (-8)*y 6 + (36)*y 7 + (-19)*y 8 + (-17)*y 9) +
  x 8 * ((-36)*y 0 + (-74)*y 1 + (-14)*y 2 + (5)*y 3 + (1)*y 4 + (-7)*y 5 + (22)*y 6 + (-19)*y 7 + (46)*y 8 + (12)*y 9) +
  x 9 * ((-14)*y 0 + (-18)*y 1 + (-32)*y 2 + (-23)*y 3 + (-3)*y 4 + (-11)*y 5 + (8)*y 6 + (-17)*y 7 + (12)*y 8 + (38)*y 9)

def front (x y : Column) : ℝ :=
  x 0 * ((137)*y 0 + (8)*y 1 + (16)*y 2 + (-3)*y 3 + (83)*y 4) +
  x 1 * ((8)*y 0 + (50)*y 1 + (30)*y 2 + (4)*y 3 + (3)*y 4) +
  x 2 * ((16)*y 0 + (30)*y 1 + (47)*y 2 + (28)*y 3 + (32)*y 4) +
  x 3 * ((-3)*y 0 + (4)*y 1 + (28)*y 2 + (43)*y 3 + (33)*y 4) +
  x 4 * ((83)*y 0 + (3)*y 1 + (32)*y 2 + (33)*y 3 + (119)*y 4)

def donorCol (x : Minor) : Column := ![x 10,x 11,x 12,x 13,x 14]
def diffCol (x : Minor) : Column := ![- x 1 - x 2 - x 3, - x 4 - x 5 - x 6, - x 7 - x 8, x 7 - x 9, x 8 + x 9]
def col (i : Fin 3) (x : Minor) : Column :=
  ![donorCol x,donorCol x - diffCol x,diffCol x] i

def bil (i : Fin 3) (x y : Minor) := back x y + front (col i x) (col i y)
def q (i : Fin 3) (x : Minor) := bil i x x

set_option maxHeartbeats 3000000 in
theorem back_line (x y : Minor) (s : ℝ) :
    back (x+s • y) (x+s • y) = back x x + 2*s*back x y+s^2*back y y := by
  simp [back,smul_eq_mul]
  ring

theorem front_line (x y : Column) (s : ℝ) :
    front (x+s • y) (x+s • y) = front x x + 2*s*front x y+s^2*front y y := by
  simp [front,smul_eq_mul]
  ring

theorem col_line (i : Fin 3) (x y : Minor) (s : ℝ) :
    col i (x+s • y) = col i x + s • col i y := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [col,donorCol,diffCol,smul_eq_mul] <;> ring

theorem q_line (i : Fin 3) (x y : Minor) (s : ℝ) :
    q i (x+s • y) = q i x + 2*s*bil i x y+s^2*q i y := by
  unfold q bil
  rw [col_line,back_line,front_line]
  ring

end Hex
end Rim
#print axioms Rim.Hex.q_line
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
