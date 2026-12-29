import NetSlowCoreBoundaryRepairOperator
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
open Hex
namespace OrbitMetric
namespace Repair
variable {C b K : ℝ}

def innerQ (C : ℝ) := family C 0

theorem symmetric (C : ℝ) (x y : Minor) : innerQ C x y = innerQ C y x := by
  have e := family_line C 0 x y 1
  have d := family_line C 0 y x 1
  rw [one_smul,add_comm x y] at e
  rw [one_smul] at d
  unfold innerQ
  linarith only [e,d]

theorem mix (C : ℝ) (x y z : Minor) (t : ℝ) :
    innerQ C x (y+t • z) = innerQ C x y + t*innerQ C x z := by
  simp only [innerQ,family,value_add]
  ring

theorem mix_left (C : ℝ) (x y z : Minor) (t : ℝ) :
    innerQ C (x+t • y) z = innerQ C x z + t*innerQ C y z := by
  rw [symmetric,mix,symmetric C z x,symmetric C z y]

theorem iz (C : ℝ) (x : Minor) : innerQ C x 0 = 0 := by
  have h := mix C x 0 0 1
  simpa using h

theorem iscale (C : ℝ) (x y : Minor) (t : ℝ) :
    innerQ C x (t • y) = t*innerQ C x y := by simpa [iz] using mix C x 0 y t

theorem iadd (C : ℝ) (x y z : Minor) :
    innerQ C x (y+z) = innerQ C x y + innerQ C x z := by simpa using mix C x y z 1

theorem isub (C : ℝ) (x y z : Minor) :
    innerQ C x (y-z) = innerQ C x y - innerQ C x z := by
  simpa [sub_eq_add_neg] using mix C x y z (-1)

theorem pull_inner (C : ℝ) (i : Fin 9) (x y : Minor) :
    innerQ C (tr i x) (tr i y) = family C i x y := by
  simp only [innerQ,family,value,tr_apply,transform_id]

theorem ipos (hc : C ∈ Icc 1 4) {x : Minor} (nx : x ≠ 0) : 0 < innerQ C x x := by
  have h := lower_bound hc 0 x
  rw [transform_id] at h
  exact (mul_pos (by norm_num) (mass_pos nx)).trans_le h

theorem icont (C : ℝ) : Continuous (fun p : Minor × Minor => innerQ C p.1 p.2) := by
  have f := (smoothQ C 0).continuous
  have e (x y : Minor) : innerQ C x y = (sizeQ C 0 (x+y)-sizeQ C 0 x-sizeQ C 0 y)/2 := by
    have h := family_line C 0 x y 1
    rw [one_smul] at h
    unfold innerQ
    linarith only [h]
  simp_rw [e]
  fun_prop

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.icont
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
