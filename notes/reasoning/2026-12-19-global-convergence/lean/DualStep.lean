import DualBody
import DualRule
namespace GlobalEnvZ.Priced.Dual
open Nine Flow Set Delivery
noncomputable section

def field (r : Rule) := (r.d:ℝ) • B 1 + (r.j:ℝ) • Z + (r.g:ℝ) • P +
  (r.i:ℝ) • U + (r.q:ℝ) • Q + (r.h:ℝ) • H

def step (r : Rule) (x : X) := x + (1/800:ℝ) • field r x

def transpose (r : Rule) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => v ⬝ᵥ step r (Pi.single i 1)
    map_add' := by intro x y; ext i; exact add_dotProduct _ _ _
    map_smul' := by intro c x; ext i; exact smul_dotProduct _ _ _ }

theorem coord (r : Rule) (v : X) (i : Fin 6) :
    transpose r v i = v ⬝ᵥ step r (Pi.single i 1) := rfl

set_option maxHeartbeats 1800000 in
theorem pair (r : Rule) (v x : X) :
    transpose r v ⬝ᵥ x = v ⬝ᵥ step r x := by
  simp [dotProduct,Fin.sum_univ_succ,coord,step,field,B,Z,P,U,Q,H,vec,
    Pi.single_apply,-mul_eq_zero]
  ring

set_option maxHeartbeats 1800000 in
theorem identity (r : Rule) (v : Row) :
    transpose r (lift v) = (800:ℝ)⁻¹ • lift (image r v) := by
  ext i
  fin_cases i <;> simp [coord,dotProduct,Fin.sum_univ_succ,step,field,B,Z,P,U,Q,H,
    vec,Pi.single_apply,lift,image,-mul_eq_zero] <;> ring

def ball (p : Delivery.Family) := polar (p.data.ball 0)

theorem full (p : Delivery.Family) : Body (ball p) := body (p.body ⟨le_rfl,zero_le_one⟩)

theorem safe (p : Delivery.Family) {r : Rule} (h : Valid p.data r) : Safe (ball p) (field r) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have keep := p.data.preserve_pair 0 p.ok h0 (p.body h0) (m := 800) (by norm_num)
    (fun _ => image r) h (transpose r) (fun v => by simpa using identity r v)
  refine ⟨1/800,by norm_num,fun x hx v hv => ?_⟩
  change v ⬝ᵥ step r x ≤ 1
  rw [← pair]
  exact hx _ (keep v hv)

#print axioms safe
end
end GlobalEnvZ.Priced.Dual
