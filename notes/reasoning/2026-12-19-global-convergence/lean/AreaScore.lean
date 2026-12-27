import AreaTangent
import NineGlobal
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section

theorem wedge_parallel {x y : X} (hw : wedge x y = 0) (i j : Fin 6) :
    x i * y j = x j * y i := by
  have e : ∀ k, x (left k)*y (right k) = x (right k)*y (left k) :=
    fun k => sub_eq_zero.mp (congrFun hw k)
  simp [Fin.forall_fin_succ,left,right] at e
  fin_cases i <;> fin_cases j <;> simp <;> grind

theorem score_pos {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < max (gauge Cert.data.ball (wedge x y)) |x ⬝ᵥ y| := by
  by_cases hw : wedge x y = 0
  · apply lt_max_of_lt_right
    apply abs_pos.mpr
    intro hp
    apply hy
    ext i
    apply (mul_eq_zero.mp (show (x ⬝ᵥ x)*y i = 0 from ?_)).resolve_left
      (mt dotProduct_self_eq_zero.mp hx)
    calc
      _ = (x ⬝ᵥ y)*x i := by
        simp only [dotProduct,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        linear_combination x j * wedge_parallel hw j i
      _ = 0 := by rw [hp,zero_mul]
  exact lt_max_of_lt_left ((gauge_pos body.absorbs (body.compact.isVonNBounded ℝ)).mpr hw)

def score (x y : X) := max (gauge Cert.data.ball (wedge x y)) |x ⬝ᵥ y|

theorem score_scale (x y : X) {r : ℝ} (hr : 0 ≤ r) : score x (r • y) = r*score x y := by
  have h : wedge x (r • y) = r • wedge x y := by ext; simp [wedge]; ring
  unfold score
  rw [h,gauge_smul_of_nonneg hr,dotProduct_smul,smul_eq_mul,smul_eq_mul,abs_mul,
    abs_of_nonneg hr,mul_max_of_nonneg _ _ hr]

theorem score_cont : Continuous (Function.uncurry score) := by
  unfold Function.uncurry score
  apply Continuous.max
  · apply (continuous_gauge body.cv body.neighborhood).comp
      (f := fun p : X × X => wedge p.1 p.2)
    unfold wedge
    fun_prop
  · unfold dotProduct
    fun_prop

theorem pick_smul (c : ℝ) (x : Species) : pick (c • x) = c • pick x := by
  ext i
  fin_cases i <;> simp [pick,vec,mul_add]

theorem pick_cont : Continuous pick := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pick,vec] <;> fun_prop

def directions : Set Species := {v | envzCons v = 0 ∧ ‖v‖ = 1}

theorem directions_compact : IsCompact directions := by
  have c : Continuous envzCons := envzCons.continuous_of_finiteDimensional
  have h := (isCompact_sphere (0:Species) 1).inter_left (isClosed_eq c continuous_const
    (g := fun _ => (0 : Fin 2 → ℝ)))
  simpa [directions,Metric.sphere,dist_zero_right,Set.ofPred_and] using h

theorem pick_ne {v : Species} (h : v ∈ directions) : pick v ≠ 0 := by
  intro e
  have a := h.2
  rw [pick_eq h.1 e,norm_zero] at a
  exact zero_ne_one a

def motion (k : Nine.Rates) (m E R : ℝ) (x : Species) := pick (velocity k m E R x)

theorem motion_cont (k : Nine.Rates) (m E R : ℝ) : Continuous (motion k m E R) :=
  pick_cont.comp (Sensor.smooth_velocity k m E R).continuous

def gap (k : Nine.Rates) (m E R : ℝ) (x y : Species) :=
  score (motion k m E R x) (pick (y-x))

theorem gap_cont (k : Nine.Rates) (m E R : ℝ) :
    Continuous (Function.uncurry (gap k m E R)) :=
  score_cont.comp (f := fun p : Species × Species => (motion k m E R p.1, pick (p.2-p.1))) (((motion_cont k m E R).comp continuous_fst).prodMk
    (pick_cont.comp (continuous_snd.sub continuous_fst)))

#print axioms score_pos

end
end GlobalEnvZ.Area
