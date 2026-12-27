import NetDoseBalances
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

theorem compare {E' R' : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (hx : Growth.PositiveSteady k m E' R' x)
    (h : p 7 ≤ p 0) :
    let v := delta p x
    v 1 = v 2 ∧ Order 1 (v 0) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  intro v
  have p0 := hp.1
  have a := balances hp
  have b := balances hx
  have eq (i : Fin 8) : p i*(1+v i) = x i := recover p0 x i
  have same : v 1 = v 2 := by
    have z : k 2*p 1*(1+v 1) = k 2*p 1*(1+v 2) := by
      rw [mul_assoc,eq,b.atp,a.atp,mul_assoc,eq]
    exact add_left_cancel (mul_left_cancel₀ (mul_pos (hk 2) (p0 1)).ne' z)
  have pos (i : Fin 8) : 0 < 1+1*v i := by
    rw [one_mul]
    exact pos_of_mul_pos_right ((eq i).symm ▸ hx.1 i : 0 < p i*(1+v i)) (p0 i).le
  refine ⟨same,pos 0,pos 6,pos 3,
    pair p0 (add_pos (add_pos (hk 9) (hk 10)) hm) a.phosphatase b.phosphatase,
    pair p0 (add_pos (add_pos (hk 6) (hk 7)) hm) a.kinase b.kinase,?_,?_,?_⟩
  · rw [← same]
    have h0 : 0 ≤ (k 0+m)*p 0 - m*p 7 := by
      linarith only [mul_pos (hk 0) (p0 0),mul_le_mul_of_nonneg_left h hm.le]
    apply weighted h0 (show 0 ≤ 2*m*p 7 by have := p0 7; positivity)
      (mul_pos (hk 1) (p0 1)) (by linarith only [a.adp])
    rw [mul_assoc,eq,b.adp]
    linear_combination -(k 0+m)*(eq 0) -m*(eq 7)
  · apply weighted (mul_pos hm (p0 6)).le (mul_pos (add_pos (hk 10) hm) (p0 7)).le
      (mul_pos (hk 7) (p0 5)) a.output
    rw [mul_assoc,eq,b.output,mul_assoc,eq,mul_assoc,eq]
  · apply weighted (mul_pos (add_pos (hk 7) hm) (p0 5)).le (mul_pos hm (p0 3)).le
      (mul_pos (hk 4) (p0 2)) a.input
    rw [mul_assoc,eq,b.input,mul_assoc,eq,mul_assoc,eq]

#print axioms compare
end Dose
end
end GlobalEnvZ.Crossing.Net
