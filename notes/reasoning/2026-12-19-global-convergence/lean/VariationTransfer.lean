import VariationInputTest
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding

def action (k : Nine.Rates) (m E R : ℝ) (u : Bundle) (v : Species) : ℝ :=
  u.2 (fderiv ℝ (velocity k m E R) u.1 v) + m*u.2 v

theorem action_formula {u : Bundle} (tr : u.2 (C-U) = 0) (v : Species) :
    action k m E R u v = u.2 (linear k v) +
      k 8*(u.1 6*v 0+u.1 0*v 6)*u.2 (H-A) := by
  rw [action,jac,map_add,map_add,map_sub,map_smul,map_smul,map_smul,tr]
  simp
  ring

theorem actions {u : Bundle} (tr : u.2 (C-U) = 0) :
    action k m E R u (C-U) = k 7 * (u.2 Z-u.2 U) ∧
    action k m E R u U = -(k 8*u.1 0*u.2 (H-A)) ∧
    action k m E R u A = k 0*(u.2 Z-u.2 A)+k 8*u.1 6*u.2 (H-A) ∧
    action k m E R u Z = k 1*(u.2 A-u.2 Z)-k 2*(u.2 Z-u.2 T) ∧
    action k m E R u T = k 3*(u.2 Z-u.2 T)-k 4*u.2 T := by
  have eq := sub_eq_zero.mp ((u.2.map_sub C U).symm.trans tr)
  have ca : linear k Z = k 1 • (A-Z)+k 2 • (T-Z) := by simp [linear,Z]
  have ct : linear k T = k 3 • (Z-T)-k 4 • T := by simp [linear,T]
  obtain ⟨a,b,c,_⟩ := columns k
  simp only [action_formula tr,a,b,c,ca,ct,map_add,map_smul,map_sub,map_zero,eq,
    smul_eq_mul,Pi.sub_apply]
  simp [A,Z,T,H,C,U]
  ring

#print axioms actions

def P (k : Nine.Rates) := k 1 • (A-Z)
def Q (k : Nine.Rates) := k 2 • (Z-T)
def W (k : Nine.Rates) := (k 2*k 4/k 3) • T

theorem rows (hk : ∀ i, 0 < k i) {u : Bundle} (pos : 0 < u.1 0)
    (tr : u.2 (C-U) = 0) (link : action k m E R u (Z-U) = 0) :
    action k m E R u (P k) = -k 0 * u.2 (P k) +
      k 1*(1+u.1 6/u.1 0)*(u.2 (Q k)-u.2 (P k)) ∧
    action k m E R u (Q k) = k 2*(u.2 (P k)-u.2 (Q k)) +
      k 3*(u.2 (W k)-u.2 (Q k)) ∧
    action k m E R u (W k) = k 4*(u.2 (Q k)-u.2 (W k)) := by
  obtain ⟨_,b,c,e,f⟩ := actions (k := k) (m := m) (E := E) (R := R) tr
  have sub (v w : Species) : action k m E R u (v-w) =
      action k m E R u v - action k m E R u w := by simp [action]; ring
  have scale (r : ℝ) (v : Species) : action k m E R u (r • v) =
      r * action k m E R u v := by simp [action]; ring
  rw [sub,e,b,map_sub,sub_eq_zero] at link
  have p := (hk 3).ne'
  simp only [P,Q,W,scale,sub,c,e,f,map_smul,map_sub,smul_eq_mul]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination (k 1*u.1 6) * link
  · field_simp
    ring
  · field_simp

#print axioms rows

end Binding
end
end GlobalEnvZ.Variation
