import NetDose
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

variable {A T W U C Y H B L e σ : ℝ}

theorem product {a b x y : ℝ} (hs : σ = 1 ∨ σ = -1) (pa : 0 ≤ 1+σ*a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1) (ax : a ≤ x) (by' : b ≤ y) :
    a+b+σ*a*b ≤ 2*x+y := by
  have e := mul_le_mul_of_nonneg_left by' pa
  have f : 0 ≤ 1+σ*y := by rcases hs with rfl|rfl <;> linarith
  have g : 1+σ*y ≤ 2 := by rcases hs with rfl|rfl <;> linarith
  linarith only [e,mul_le_mul_of_nonneg_left ax f,mul_le_mul_of_nonneg_right g hx]

theorem same (hb : 10 ≤ B) (hl : 1 ≤ L) (he : 0 ≤ e) (le : e ≤ 1/10)
    (h : Fits B L e A T W U C Y H) (ha : 0 ≤ A) (hy : 0 ≤ Y)
    (yc : Y ≤ C) (ta : A ≤ T) (ah : A ≤ H) (tw : T ≤ max C W)
    (hs : σ = 1 ∨ σ = -1) (pa : 0 ≤ 1+σ*A) (pw : 0 ≤ 1+σ*W)
    (h1 : H = A+Y+σ*A*Y) (h2 : C = W+U+σ*W*U) :
    Small e A T W U C Y H := by
  have w : W ≤ 3*e := by
    apply le_of_mul_le_mul_left _ (show 0 < B by linarith)
    linarith only [(abs_le.mp h.1).2,ha,ta,hy,yc,ah,mul_le_mul_of_nonneg_right hb he,he]
  have u : U ≤ 2*e := by
    apply le_of_mul_le_mul_left _ (show 0 < 600*L-3 by linarith)
    linarith only [(abs_le.mp h.2).2,mul_nonneg (by linarith : 0 ≤ 200*L-1) hy,
      yc,hy,ha,ah,mul_le_mul_of_nonneg_right hl he,he]
  have c : C ≤ 8*e := by
    rw [h2]
    linarith only [product hs pw (by positivity : 0 ≤ 3*e) (by positivity : 0 ≤ 2*e)
      (by linarith) w u]
  have t : T ≤ 8*e := tw.trans (max_le c (by linarith))
  have y : Y ≤ 8*e := yc.trans c
  have a : A ≤ 8*e := ta.trans t
  have g : H ≤ 24*e := by
    rw [h1]
    linarith only [product hs pa (by positivity : 0 ≤ 8*e) (by positivity : 0 ≤ 8*e)
      (by linarith) a y]
  have ww : -(30*e) ≤ W := by
    apply le_of_mul_le_mul_left _ (show 0 < B by linarith)
    linarith only [(abs_le.mp h.1).1,a,t,c,g,mul_le_mul_of_nonneg_right hb he,he]
  apply finish hl he h <;> apply abs_le.mpr <;> constructor <;>
    linarith only [ha,hy,yc,ta,ah,a,y,t,w,ww,c,g,he]

#print axioms same
end Dose
end
end GlobalEnvZ.Crossing.Net
