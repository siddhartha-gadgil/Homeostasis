import NetSlowCoreBoundaryWindowMobileFrame
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M : ℝ} {w : Six}

variable {δ A B C D V X G H Z : ℝ}

theorem middle (f : Frame q M m δ A B C D V X G H Z)
    {L : ℝ} (floor : 3*M ≤ L) (donor : V+3*M ≤ L) (pool : X+19*M ≤ L)
    (lo : -(δ*(2*M)) ≤ δ*H) (hi : H ≤ 2*M)
    (eq : rate δ A B C D V X G H Z m δ = 0) : G+δ*H ≤ L := by
  have lim : G ≤ L-21/10*M := by
    apply le_of_mul_le_mul_left _ f.strict
    unfold rate at eq
    linarith only [eq,mul_le_mul_of_nonneg_left lo f.bp,
      mul_le_mul_of_nonneg_left donor f.ap,mul_nonneg f.ap f.size.le,
      mul_le_mul_of_nonneg_left pool (mul_nonneg f.dp f.bp),mul_nonneg (mul_nonneg f.dp f.bp) f.size.le,
      mul_le_mul_of_nonneg_left floor f.growth,mul_nonneg f.growth f.size.le]
  linarith only [lim,mul_le_mul_of_nonneg_left hi f.dp,
    mul_le_mul_of_nonneg_right f.cap f.size.le,f.size]

theorem top_tilt (f : Frame q M m δ A B C D V X G H Z)
    {L : ℝ} (floor : 3*M ≤ L) (donor : V+3*M ≤ L) (pool : X+19*M ≤ L)
    (hi : 2*M ≤ H)
    (eq : rate δ A B C D V X G H Z m (57/50) = 0) : G+57/50*H ≤ L := by
  by_contra! gt
  have hp : 0 < H := by linarith [f.size]
  have u := mul_nonneg f.bp (show 0 ≤ G+H-X by linarith [f.complex,f.size])
  have a := mul_nonneg f.ap (show 0 ≤ G-V+57/50*H by linarith [f.size])
  have b := mul_nonneg f.growth (show 0 ≤ G+57/50*H by linarith [f.size])
  have z := (abs_le.mp (scaled f.cp f.out f.bound)).2
  have drain : C*Z-D*H ≤ -(33/2)*q*H := by
    linarith only [z,mul_le_mul_of_nonneg_right f.loss hp.le,
      mul_le_mul_of_nonneg_left hi (show 0 ≤ D by linarith [f.loss,f.scale]),mul_pos f.scale f.size]
  have t := mul_le_mul_of_nonneg_left drain (show 0 ≤ 57/50-δ by linarith [f.cap])
  unfold rate at eq
  linarith only [eq,u,a,b,t,mul_le_mul_of_nonneg_right f.cap (mul_pos f.scale hp).le,
    mul_le_mul_of_nonneg_right f.small hp.le,mul_le_mul_of_nonneg_right f.low hp.le,
    mul_pos f.scale hp]
end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.top_tilt
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
