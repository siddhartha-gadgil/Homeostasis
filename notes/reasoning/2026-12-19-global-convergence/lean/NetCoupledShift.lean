import NetCoupledFit
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

def bill (q : Coeff) (m o : ℝ) (v u : Vec) :=
  -o*v 0*u 0 - m/100000*(v 5)^2 -
    work q (v 1) (v 2) (v 3) (v 4) (v 5) (u 1) (u 2) (u 3) (u 4) (u 5)

def cost (p : Species) (l m o D I N r y : ℝ) (v : Vec) :=
  bill (tune p l) m o v (flow p l m o D I N r y v)

theorem shift_edge (hp : ∀ i, 0 < p i) (l : ℝ) (v : Vec) (b : ℝ) :
    edge p l (v+b • nullDir p) = edge p l v := by
  have add : edge p l (v+b • nullDir p) = edge p l v+b • edge p l (nullDir p) := by
    ext i
    fin_cases i <;> simp [edge,flow] <;> ring
  rw [add,right_null hp,smul_zero,add_zero]

theorem shift_bill (hp : ∀ i, 0 < p i) (l : ℝ) (v : Vec) (b : ℝ) :
    cost p l 0 1 0 0 0 0 (amount p) (v+b • nullDir p) =
    cost p l 0 1 0 0 0 0 (amount p) v := by
  have bill0 (w u : Vec) : bill (tune p l) 0 1 w u = -pairing (price (tune p l) u) w := by
    rw [symmetric]
    simp [bill,work,pairing,price]
    ring
  have orth : pairing (price (tune p l) (edge p l v)) (nullDir p) = 0 := by
    rw [symmetric,matched hp,left_null hp]
  change bill _ _ _ _ (edge p l _) = bill _ _ _ _ (edge p l v)
  rw [shift_edge hp,bill0,bill0]
  generalize price (tune p l) (edge p l v) = d at orth ⊢
  simp [pairing] at orth ⊢
  linarith only [congrArg (fun x => b*x) orth]

theorem quotient (hp : ∀ i, 0 < p i) (l : ℝ)
    (h : ∀ v : Vec, 0 ≤ cost p l 0 1 0 0 0 0 (amount p) v + (v 5)^2) (v : Vec) :
    0 ≤ cost p l 0 1 0 0 0 0 (amount p) v := by
  have nz : nullDir p 5 ≠ 0 := neg_ne_zero.mpr (add_pos (hp 4) (hp 5)).ne'
  specialize h (v+(-v 5/nullDir p 5) • nullDir p)
  rw [shift_bill hp] at h
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ nz,
    add_neg_cancel,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using h

#print axioms quotient
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
