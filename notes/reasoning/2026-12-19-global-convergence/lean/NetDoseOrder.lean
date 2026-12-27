import NetDoseSame
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

variable {A T W U C Y H B L e σ : ℝ}
def Span (v x y : ℝ) := (x ≤ v ∧ v ≤ y) ∨ (y ≤ v ∧ v ≤ x)

theorem Span.flip {v x y : ℝ} (h : Span v x y) : Span (-v) (-x) (-y) := by
  unfold Span at *
  rcases h with h|h
  · right; constructor <;> linarith
  left; constructor <;> linarith

structure Order (σ A T W U C Y H : ℝ) : Prop where
  pa : 0 < 1+σ*A
  py : 0 < 1+σ*Y
  pw : 0 < 1+σ*W
  h1 : H = A+Y+σ*A*Y
  h2 : C = W+U+σ*W*U
  sensor : Span T A ((A+H)/2)
  removal : Span C Y H
  supply : Span T C W

theorem oriented (hb : 10 ≤ B) (hl : 1 ≤ L) (he : 0 ≤ e) (le : e ≤ 1/10)
    (h : Fits B L e A T W U C Y H) (ord : Order σ A T W U C Y H)
    (hs : σ = 1 ∨ σ = -1) (ha : 0 ≤ A) : Small e A T W U C Y H := by
  have yh : Y ≤ H := by linarith only [ord.h1,mul_nonneg ha ord.py.le]
  have yc : Y ≤ C := by rcases ord.removal with h|h <;> linarith
  rcases le_or_gt 0 Y with hy|hy
  · have ah : A ≤ H := by linarith only [ord.h1,mul_nonneg hy ord.pa.le]
    have ta : A ≤ T := by rcases ord.sensor with e|e <;> linarith
    have tw : T ≤ max C W := by
      rcases ord.supply with q|q
      · exact q.2.trans (le_max_right _ _)
      exact q.2.trans (le_max_left _ _)
    exact same hb hl he le h ha hy yc ta ah tw hs ord.pa.le ord.pw.le ord.h1 ord.h2
  have ah : H < A := by linarith only [ord.h1,mul_neg_of_neg_of_pos hy ord.pa]
  have ht : A+H ≤ 2*T := by rcases ord.sensor with e|e <;> linarith
  have ch : C ≤ H := by rcases ord.removal with e|e <;> linarith
  have tw : T ≤ W := by rcases ord.supply with e|e <;> linarith
  have hu : U ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ord.pw
    linarith only [ord.h2,tw,ch,ht,ah]
  exact mixed hb hl he h ha hy.le hu yc ch ht (by linarith) tw

theorem bound (hb : 10 ≤ B) (hl : 1 ≤ L) (he : 0 ≤ e) (le : e ≤ 1/10)
    (h : Fits B L e A T W U C Y H) (ord : Order 1 A T W U C Y H) :
    Small e A T W U C Y H := by
  rcases le_total 0 A with ha|ha
  · exact oriented hb hl he le h ord (Or.inl rfl) ha
  have neg : Order (-1) (-A) (-T) (-W) (-U) (-C) (-Y) (-H) := by
    refine ⟨by linarith [ord.pa],by linarith [ord.py],by linarith [ord.pw],
      by linarith [ord.h1],by linarith [ord.h2],?_,ord.removal.flip,ord.supply.flip⟩
    rw [show (-A + -H)/2 = -((A+H)/2) by ring]
    exact ord.sensor.flip
  have f : Fits B L e (-A) (-T) (-W) (-U) (-C) (-Y) (-H) := by
    unfold Fits Close at h ⊢
    simp only [abs_le] at h ⊢
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h]
  simpa only [Small,Close,abs_neg] using oriented hb hl he le f neg (Or.inr rfl) (neg_nonneg.mpr ha)

#print axioms bound
end Dose
end
end GlobalEnvZ.Crossing.Net
