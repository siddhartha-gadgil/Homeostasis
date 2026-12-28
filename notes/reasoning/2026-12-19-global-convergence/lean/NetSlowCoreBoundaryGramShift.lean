import NetSlowCoreBoundaryGramTwelve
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
variable (P : Robust.Form)

theorem rate_shift (J : Robust.Form) (m : ℝ) (v : Species) :
    Robust.rate P (J - scalar (Fin 8) m) v =
    Robust.rate P J v - 2*m*quad P v := by
  have e : scalar (Fin 8) m = m • (1 : Robust.Form) := by
    ext i j
    by_cases h : i = j <;> simp [scalar_apply, h]
  rw [e]
  simp only [Robust.rate,quad,sub_mulVec,smul_mulVec,one_mulVec,mulVec_sub,mulVec_smul,
    dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem slope_shift (m : ℝ) (x f v : Species) :
    planeSlope P (full k m x) f v =
      planeSlope P (full k 0 x) f v - 4*m*quad P f*quad P v := by
  simp only [planeSlope,full,rate_shift]
  ring

private theorem down {d m u v w a b : ℝ} (le : d ≤ m) (pu : 0 < u) (pv : 0 < v)
    (i : a = w - 4*d*u*v) (j : b = w - 4*m*u*v) (l : a < 0) : b < 0 := by
  rw [i] at l
  rw [j]
  exact lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 4))
    pu.le) pv.le) _) l

theorem transfer_planes (A B C : Robust.Form) {d : ℝ} (pos : coercive P) (le : d ≤ m)
    (e : ∀ f v, planeSlope P A f v = planeSlope P C f v - 4*d*quad P f*quad P v)
    (g : ∀ f v, planeSlope P B f v = planeSlope P C f v - 4*m*quad P f*quad P v)
    (h : ∀ f, tangent f → Planes P A f) (f) (hf : tangent f) : Planes P B f := by
  constructor
  intro v hv o
  exact down le (pos f hf) (pos v hv) (e f v) (g f v) ((h f hf).test v hv o)

theorem region_mono {d : ℝ} (pos : coercive P) (le : d ≤ m) :
    regionP P k d ⊆ regionP P k m := by
  intro x h
  exact transfer_planes P (full k d x) (full k m x) (full k 0 x) pos le
    (slope_shift P d x) (slope_shift P m x) h

theorem twelve_modes (par : legal (k,m,E,R)) (pos : coercive P) {Y B L U d : ℝ}
    (eb : E ≤ B) (lo : L ≤ R-E) (hi : R ≤ U) (dm : d ≤ m)
    (cap : ceilingY k B ≤ Y)
    (test : ∀ a ∈ tips B, ∀ i ∈ ({0,U-L} : Set ℝ), ∀ j ∈ ({0,Y} : Set ℝ),
      OneMode P (full k d (strip a U i j))) : safe (k,m,E,R) := by
  apply twelve_planes P par pos eb lo hi cap
  intro a ha i hi j hj
  apply region_mono P (d := d) pos dm
  exact one_mode P pos (test a ha i hi j hj)

end Rim
#print axioms Rim.twelve_modes
#print axioms Rim.slope_shift
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
