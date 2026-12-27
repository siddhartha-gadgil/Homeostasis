import NetCubeRegion
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

def tilt (u : Vec) (d : ℝ) : Vec :=
  ![u 0,u 1,u 2+d*u 1,u 3,u 4,u 5]

theorem fits {v u : Vec} (q : Coeff) (d i n : ℝ) (hn : v 5 ≠ 0) (h : v 0 = u 0) :
    charge (retune q v u d i n) d i n v = tilt u d := by
  ext j
  fin_cases j <;> simp [charge,retune,tilt,h,div_mul_cancel₀ _ hn]

theorem edge_relation (p : Species) (l d : ℝ) (v : Vec) :
    let w := edge p l v
    motion p l d 0 1 0 (amount p) v = ![w 0,w 1-d*w 2,w 2,w 3,w 4,w 5] := by
  ext j
  fin_cases j <;> simp [Wide.edge,flow,motion]
  ring

theorem linear_fee (q : Coeff) (d i n b : ℝ) (v u : Vec) :
    charge q d i n (v+b • u) = charge q d i n v+b • charge q d i n u := by
  ext j
  fin_cases j <;> simp [charge] <;> ring

theorem shift (hp : ∀ j, 0 < p j) (l d i n b : ℝ) (v : Vec) :
    loss p l d i n 0 1 0 (amount p) (v+b • nullDir p) = loss p l d i n 0 1 0 (amount p) v := by
  have e : charge (weightsAt p l d i n) d i n (nullDir p) = tilt (Wide.left p l) d :=
    fits (v := nullDir p) (u := Wide.left p l) (seed l d i) d i n
      (neg_ne_zero.mpr (add_pos (hp 4) (hp 5)).ne') rfl
  have orth := left_null hp l v
  unfold loss
  rw [linear_fee,e,edge_relation,edge_relation]
  rw [shift_edge hp]
  generalize Wide.left p l = a at *
  generalize edge p l v = u at *
  generalize charge (weightsAt p l d i n) d i n v = w
  simp [pairing,tilt] at orth ⊢
  linear_combination -b*orth

theorem quotient (hp : ∀ j, 0 < p j) (l d i n : ℝ)
    (h : ∀ v : Vec, 0 ≤ loss p l d i n 0 1 0 (amount p) v + (v 5)^2) (v : Vec) :
    0 ≤ loss p l d i n 0 1 0 (amount p) v := by
  have nz : nullDir p 5 ≠ 0 := neg_ne_zero.mpr (add_pos (hp 4) (hp 5)).ne'
  specialize h (v+(-v 5/nullDir p 5) • nullDir p)
  rw [shift hp] at h
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ nz,
    add_neg_cancel,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using h

#print axioms quotient
end Cube
end
end GlobalEnvZ.Crossing.Net
