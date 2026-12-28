import NetSlowCoreBoundaryHexForms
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

def mass (x : Minor) : ℝ := x 0^2+x 1^2+x 2^2+x 3^2+x 4^2+x 5^2+x 6^2+x 7^2+x 8^2+x 9^2+x 10^2+x 11^2+x 12^2+x 13^2+x 14^2

theorem mass_pos {x : Minor} (h : x ≠ 0) : 0 < mass x := by
  have p : 0 < ∑ j, x j ^ 2 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩
  convert p using 1
  simp [mass,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 6000000 in
theorem back_bound (x : Minor) : x 0^2+x 1^2+x 2^2+x 3^2+x 4^2+x 5^2+x 6^2+x 7^2+x 8^2+x 9^2 ≤ back x x := by
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ 1/79*((79)*x 0+(103)*x 1+(20)*x 2+(-25)*x 3+(9)*x 4+(16)*x 5+(-35)*x 6+(20)*x 7+(-36)*x 8+(-14)*x 9)^2 +
      1/397607*((5033)*x 1+(1179)*x 2+(-269)*x 3+(-1559)*x 4+(-384)*x 5+(287)*x 6+(1021)*x 7+(-2138)*x 8+(20)*x 9)^2 +
      1/923082398*((183406)*x 2+(136529)*x 3+(6766)*x 4+(45740)*x 5+(20181)*x 6+(24708)*x 7+(7316)*x 8+(-143516)*x 9)^2 +
      1/2244083370630*((12235605)*x 3+(145374)*x 4+(1290866)*x 5+(-1259387)*x 6+(3001516)*x 7+(-1636154)*x 8+(-1135290)*x 9)^2 +
      1/113162493743380*((27745868)*x 4+(13266167)*x 5+(4267446)*x 6+(1424512)*x 7+(-13171113)*x 8+(-820425)*x 9)^2 +
      1/95782348209858636*((1150710059)*x 5+(382056466)*x 6+(1150139680)*x 7+(29051527)*x 8+(-23688873)*x 9)^2 +
      1/8545498321240105318*((7426282802)*x 6+(-3881727683)*x 7+(7935907254)*x 8+(5073444188)*x 9)^2 +
      1/283889442318862106*((1414423561)*x 7+(204395972)*x 8+(-1113491230)*x 9)^2 +
      1/18593461551158687303115*((355286776695)*x 8+(106727894656)*x 9)^2 +
      1288476069257/355286776695*((1)*x 9)^2 by positivity) using 1
  unfold back
  ring

theorem front_bound (x : Column) : x 0^2+x 1^2+x 2^2+x 3^2+x 4^2 ≤ front x x := by
  rw [← sub_nonneg]
  convert (show (0:ℝ) ≤ 1/136*((136)*x 0+(8)*x 1+(16)*x 2+(-3)*x 3+(83)*x 4)^2 +
      1/14025*((825)*x 1+(494)*x 2+(71)*x 3+(-32)*x 4)^2 +
      2/9092325*((11021)*x 2+(10664)*x 3+(9637)*x 4)^2 +
      1/128728365880*((1460035)*x 3+(1092157)*x 4)^2 +
      54865037/1460035*((1)*x 4)^2 by positivity) using 1
  unfold front
  ring

theorem front_nonneg (x : Column) : 0 ≤ front x x :=
  le_trans (by positivity) (front_bound x)

theorem q_nonneg (i : Fin 3) (x : Minor) : 0 ≤ q i x :=
  add_nonneg (le_trans (by positivity) (back_bound x)) (front_nonneg (col i x))

theorem q_pos {x : Minor} (h : x ≠ 0) : 0 < q 0 x := by
  apply (mass_pos h).trans_le
  have b := add_le_add (back_bound x) (front_bound (donorCol x))
  unfold mass q bil
  simp [col,donorCol] at b ⊢
  linarith only [b]

end Hex
end Rim
#print axioms Rim.Hex.q_pos
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
