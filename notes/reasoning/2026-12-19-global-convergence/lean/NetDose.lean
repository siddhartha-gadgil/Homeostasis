import NetPartitionOutput
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

variable {A T W U C Y H B L e : ℝ}

def Close (e v : ℝ) := |v| ≤ e
def Fits (B L e A T W U C Y H : ℝ) :=
  Close ((B+12)*e) (A+7*T+B*W+3*C+H) ∧
  Close (800*L*e) ((600*L-3)*U+3*C+(200*L-1)*Y+H)

def Small (e A T W U C Y H : ℝ) :=
  Close (30*e) A ∧ Close (30*e) T ∧ Close (30*e) W ∧ Close (30*e) U ∧
  Close (30*e) C ∧ Close (30*e) Y ∧ Close (30*e) H

theorem finish (hl : 1 ≤ L) (he : 0 ≤ e) (h : Fits B L e A T W U C Y H)
    (ha : Close (30*e) A) (ht : Close (30*e) T) (hw : Close (30*e) W)
    (hc : Close (30*e) C) (hy : Close (30*e) Y) (hh : Close (30*e) H) :
    Small e A T W U C Y H := by
  refine ⟨ha,ht,hw,?_,hc,hy,hh⟩
  have r := abs_le.mp h.2
  have d := abs_le.mp hc
  have y := abs_le.mp hy
  have g := abs_le.mp hh
  have p : 0 < 600*L-3 := by linarith
  have q : 0 ≤ 200*L-1 := by linarith
  have le := mul_le_mul_of_nonneg_right hl he
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [he,le,r.1,d.2,g.2,mul_le_mul_of_nonneg_left y.2 q]
  apply le_of_mul_le_mul_left _ p
  linarith only [he,le,r.2,d.1,g.1,mul_le_mul_of_nonneg_left y.1 q]

theorem mixed (hb : 10 ≤ B) (hl : 1 ≤ L) (he : 0 ≤ e) (h : Fits B L e A T W U C Y H)
    (ha : 0 ≤ A) (hy : Y ≤ 0) (hu : U ≤ 0) (yc : Y ≤ C) (ch : C ≤ H)
    (ht : A+H ≤ 2*T) (th : H ≤ T) (tw : T ≤ W) :
    Small e A T W U C Y H := by
  have w : W ≤ 3*e-11/10*Y := by
    apply le_of_mul_le_mul_left _ (show 0 < B by linarith)
    linarith only [(abs_le.mp h.1).2,ha,yc,ch,th,
      mul_le_mul_of_nonneg_right hb he,mul_le_mul_of_nonpos_right hb hy,he]
  have y : -6*e ≤ Y := by
    have a : 0 ≤ 600*L-3 := by linarith
    have b := mul_le_mul_of_nonpos_right hl hy
    have d := mul_le_mul_of_nonneg_right hl he
    apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
    linarith only [(abs_le.mp h.2).1,mul_nonpos_of_nonneg_of_nonpos a hu,
      b,d,he,w,ch,th,tw,hy]
  apply finish hl he h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [ha,hy,yc,ch,th,tw,ht,w,y,he]

#print axioms mixed
end Dose
end
end GlobalEnvZ.Crossing.Net
