import VariationVisible
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
open Matrix
def A : Species := ![1,0,0,-1,0,0,0,0]
def Z : Species := ![0,1,0,-1,0,0,0,0]
def T : Species := ![0,0,1,-1,0,0,0,0]
def H : Species := ![0,0,0,-1,0,0,-1,1]
def C : Species := ![0,0,0,-1,0,1,-1,0]
def U : Species := ![0,0,0,0,1,0,-1,0]

def linear (k : Nine.Rates) (v : Species) : Species :=
  (k 0*v 0) • (Z-A) + (k 1*v 1) • (A-Z) + (k 2*v 1) • (T-Z) +
    (k 3*v 2) • (Z-T) - (k 4*v 2) • T + (k 6*v 5) • (U-C) +
    (k 7*v 5) • (Z-C) + ((k 9+k 10)*v 7) • (A-H) + (k 10*v 7) • U

set_option maxHeartbeats 800000 in
theorem jac (k : Nine.Rates) (m E R : ℝ) (x v : Species) :
    fderiv ℝ (velocity k m E R) x v = linear k v - m • v +
      (k 5*(x 4*v 3+x 3*v 4)) • (C-U) + (k 8*(x 6*v 0+x 0*v 6)) • (H-A) := by
  have a := (envzNet.hasFDerivAt_massActionField k x).add
    (((hasFDerivAt_id (𝕜 := ℝ) x).const_sub (![0,E,0,0,R,0,0,0] : Species)).const_smul m)
  refine (DFunLike.congr_fun a.fderiv v).trans ?_
  change (envzNet.massActionJacobian k x).mulVecLin v + m • (-v) = _
  rw [envz_jacobian,mulVecLin_apply]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_succ,linear,A,Z,T,H,C,U] <;> ring

@[simp] theorem massA : envzCons A = 0 := by ext i; fin_cases i <;> simp [envzCons,A]
@[simp] theorem massZ : envzCons Z = 0 := by ext i; fin_cases i <;> simp [envzCons,Z]
@[simp] theorem massT : envzCons T = 0 := by ext i; fin_cases i <;> simp [envzCons,T]
@[simp] theorem massH : envzCons H = 0 := by ext i; fin_cases i <;> simp [envzCons,H]
@[simp] theorem massC : envzCons C = 0 := by ext i; fin_cases i <;> simp [envzCons,C]
@[simp] theorem massU : envzCons U = 0 := by ext i; fin_cases i <;> simp [envzCons,U]

theorem expand {v : Species} (hv : envzCons v = 0) :
    v = v 0 • A + v 1 • Z + v 2 • T + v 7 • H + v 5 • C + v 4 • U := by
  have a : v 0 + v 1 + v 2 + v 3 + v 5 + v 7 = 0 := congrFun hv 0
  have b : v 4 + v 5 + v 6 + v 7 = 0 := congrFun hv 1
  funext i
  fin_cases i <;> simp [A,Z,T,H,C,U] <;> linarith

#print axioms jac
end Binding
end
end GlobalEnvZ.Variation
