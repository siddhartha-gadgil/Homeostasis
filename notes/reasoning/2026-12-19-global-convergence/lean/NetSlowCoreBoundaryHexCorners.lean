import NetSlowCoreBoundaryHexTest0
import NetSlowCoreBoundaryHexTest1
import NetSlowCoreBoundaryHexTest2
import NetSlowCoreBoundaryHexTest3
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

theorem corners {C A Y : ℝ} (hc : C = 2 ∨ C = 4) (ha : A = 0 ∨ A = 2)
    (hy : Y = 0 ∨ Y = 11) (i : Fin 3) (x : Minor) :
    mass x ≤ residual C A Y i x := by
  rcases hc with rfl|rfl <;> rcases ha with rfl|rfl <;> rcases hy with rfl|rfl <;> fin_cases i
  · exact corner0 x
  · exact corner1 x
  · exact corner2 x
  · exact corner3 x
  · exact corner4 x
  · exact corner5 x
  · exact corner6 x
  · exact corner7 x
  · exact corner8 x
  · exact corner9 x
  · exact corner10 x
  · exact corner11 x
  · exact corner12 x
  · exact corner13 x
  · exact corner14 x
  · exact corner15 x
  · exact corner16 x
  · exact corner17 x
  · exact corner18 x
  · exact corner19 x
  · exact corner20 x
  · exact corner21 x
  · exact corner22 x
  · exact corner23 x

set_option maxHeartbeats 2200000 in
theorem bil_line (i : Fin 3) (x y z : Minor) (t : ℝ) :
    bil i x (y+t • z) = bil i x y + t*bil i x z := by
  unfold bil
  rw [col_line]
  simp [front,back,smul_eq_mul]
  ring

theorem bil_mix (i : Fin 3) (x y z : Minor) (t : ℝ) :
    bil i x (y+t • (z-y)) = bil i x y + t*(bil i x z-bil i x y) := by
  have e := bil_line i x y (z-y) 1
  rw [one_smul,add_sub_cancel,one_mul] at e
  rw [bil_line,show bil i x (z-y) = bil i x z - bil i x y by linarith only [e]]

set_option maxHeartbeats 2600000 in
theorem compound_mix (A Y : ℝ) (x : Minor) (t : ℝ) :
    compound (2+t*(4-2)) A Y x =
    compound 2 A Y x + t • (compound 4 A Y x - compound 2 A Y x) := by
  ext i
  fin_cases i <;> simp [compound,smul_eq_mul] <;> ring

theorem decrease {C A Y : ℝ} (hc : C ∈ Icc 2 4) (ha : A = 0 ∨ A = 2)
    (hy : Y = 0 ∨ Y = 11) {i : Fin 3} {x : Minor} (nx : x ≠ 0)
    (mx : ∀ j, q j x ≤ q i x) : 2 * bil i x (compound C A Y x) < 0 := by
  apply Wide.along (fun c => 2*bil i x (compound c A Y x)) (by norm_num) hc.1 hc.2
  · intro t
    rw [compound_mix,bil_mix]
    ring
  intro c h
  have a := corners h ha hy i x
  unfold residual at a
  linarith only [a,penalty_le mx,mass_pos nx]

end Hex
end Rim
#print axioms Rim.Hex.decrease
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
