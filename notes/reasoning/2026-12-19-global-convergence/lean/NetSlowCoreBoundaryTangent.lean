import NetSlowCoreBoundaryDetector
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.CRN Matrix Growth.Jacobian

theorem project (v : Species) (h : envzCons v = 0) :
    keep *ᵥ (full k m x *ᵥ v) = block k m x *ᵥ (keep *ᵥ v) := by
  rw [full,block,← kinetic_eq,scalar_apply,scalar_apply,← smul_one_eq_diagonal,
    ← smul_one_eq_diagonal,sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,
    one_mulVec,mulVec_sub,mulVec_smul,← mulVec_mulVec,fixed_projection h,← mulVec_mulVec]

def pull (P : Matrix (Fin 6) (Fin 6) ℝ) : Robust.Form := keepᵀ * P * keep

theorem tangent_form (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ P : Robust.Form, ∀ v : Species, envzCons v = 0 → v ≠ 0 →
      0 < quad P v ∧ Robust.rate P (full k m p) v < 0 := by
  obtain ⟨P,eq,_,pos⟩ := converse_lyapunov (balanced_hurwitz hk hm hp)
  refine ⟨pull P,?_⟩
  intro v h n
  have nz : keep *ᵥ v ≠ 0 := by
    intro z
    apply n
    rw [← fixed_projection h,z,mulVec_zero]
  have e (a b : Species) : a ⬝ᵥ (pull P *ᵥ b) = (keep *ᵥ a) ⬝ᵥ (P *ᵥ (keep *ᵥ b)) := by
    rw [pull,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  constructor
  · rw [quad,e]
    exact pos _ nz
  rw [Robust.rate,e,e,project _ h,mulVec_dotProduct_eq,← dotProduct_add,mulVec_mulVec,
    mulVec_mulVec (keep *ᵥ v),← add_mulVec,eq,neg_mulVec,one_mulVec,dotProduct_neg]
  exact neg_neg_of_pos (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg ((keep *ᵥ v) i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp nz)))

#print axioms project
#print axioms tangent_form
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
