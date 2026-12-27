import DualBody
import FaceTest
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery Moving
noncomputable section

def bind (x : X) := vec (-x 0) 0 0 (x 0) 0 0

def field (r : Map) := (r.d:ℝ) • B 0 + (r.l:ℝ) • bind + (r.j:ℝ) • Z + (r.g:ℝ) • P +
  (r.u:ℝ) • U + (r.q:ℝ) • Q + (r.h:ℝ) • H

def step (r : Map) (x : X) := x + (1/80000:ℝ) • field r x

def transpose (r : Map) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v i => v ⬝ᵥ step r (Pi.single i 1)
    map_add' := by intro x y; ext i; exact add_dotProduct _ _ _
    map_smul' := by intro c x; ext i; exact smul_dotProduct _ _ _ }

theorem coord (r : Map) (v : X) (i : Fin 6) :
    transpose r v i = v ⬝ᵥ step r (Pi.single i 1) := rfl

set_option maxHeartbeats 1800000 in
theorem pair (r : Map) (v x : X) :
    transpose r v ⬝ᵥ x = v ⬝ᵥ step r x := by
  simp [dotProduct,Fin.sum_univ_succ,coord,step,field,bind,B,Z,P,U,Q,H,vec,
    Pi.single_apply,-mul_eq_zero]
  ring

set_option maxHeartbeats 1800000 in
theorem single (r : Map) (v : Row) :
    transpose r (lift v) = (80000:ℝ)⁻¹ • lift (r.image v) := by
  ext i
  fin_cases i <;> simp [coord,dotProduct,Fin.sum_univ_succ,step,field,bind,B,Z,P,U,Q,H,
    vec,Pi.single_apply,lift,Map.image,-mul_eq_zero] <;> ring

variable {p : Frame} {s : ℝ} {a b : Map}

def op (a b : Map) (s : ℝ) :=
  (1-s) • transpose a + s • transpose b

theorem op_apply (v : X) : op a b s v = (1-s) • transpose a v + s • transpose b v := rfl

theorem vertex (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1) (h : Valid p a b)
    {i : ℕ} (hi : i < p.n) : op a b s (p.point s i) ∈ p.ball s := by
  obtain ⟨r,hr⟩ := h i hi
  unfold checked at hr
  convert contains hb hs (by norm_num : 0 < (80000:ℕ)) hr using 1
  simp only [op_apply,Frame.point,
    blend,map_add,map_smul,single]
  norm_num
  module

theorem safe (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1) (h : Valid p a b) :
    Safe (Dual.polar (p.ball s)) ((1-s) • field a + s • field b) := by
  have keep : p.ball s ⊆ op a b s ⁻¹' p.ball s := by
    apply convexHull_min
    · intro y hy
      rcases hy with ⟨i,rfl⟩|hn
      · exact vertex hb hs h i.isLt
      change -y ∈ p.corners s at hn
      obtain ⟨i,hi⟩ := hn
      have hv := p.neg_mem s (vertex hb hs h i.isLt)
      rw [show p.point s i.val = -y from hi,map_neg,neg_neg] at hv
      exact hv
    · exact hb.cv.linear_preimage (op a b s).toLinearMap
  refine ⟨1/80000,by norm_num,fun x hx v hv => ?_⟩
  have h' := hx _ (keep hv)
  change op a b s v ⬝ᵥ x ≤ 1 at h'
  convert h' using 1
  simp only [op_apply,add_dotProduct,
    smul_dotProduct,pair,step,Pi.add_apply,Pi.smul_apply,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

#print axioms safe
end
end GlobalEnvZ.Priced.Face
