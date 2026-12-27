import VariationPhase
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R))

variable {x v : ℤ → Species} {τ : ℤ → ℝ}

theorem phase_bound (hm : 0 < m) (h : invariant k m E R S)
    (a : q.NormalChain S x v τ) :
    ∃ B : ℝ, ∀ t : ℝ, ∃ c : ℝ,
      ‖q.push t (x 0) (v 0) - c • velocity k m E R (q.move t (x 0))‖ ≤ B := by
  obtain ⟨B,b⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod h.1.compact).exists_bound_of_continuousOn
    q.push_regular.continuous.continuousOn
  refine ⟨B,fun t => ?_⟩
  let i := ⌊t⌋
  let s := t - (i:ℝ)
  have eq : s + i = t := sub_add_cancel _ _
  have hs : s ∈ Icc (0:ℝ) 1 := by
    unfold s i
    constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]
  obtain ⟨mx,c,mv⟩ := q.phase_samples hm h a i
  refine ⟨c,?_⟩
  rw [← eq,q.push_add,q.move_add,mx,ContinuousLinearMap.comp_apply,mv,map_add,map_smul,
    q.push_velocity hm h (a.2 i).1,add_sub_cancel_right]
  exact ((q.push s (x i)).le_of_opNorm_le (b (s,x i) ⟨hs,(a.2 i).1⟩) _).trans
    (mul_le_of_le_one_right ((norm_nonneg _).trans (b (s,x i) ⟨hs,(a.2 i).1⟩)) (a.2 i).2.1)

theorem phase_nonzero (hm : 0 < m) (h : invariant k m E R S)
    (a : q.NormalChain S x v τ) (t c : ℝ) :
    q.push t (x 0) (v 0) ≠ c • velocity k m E R (q.move t (x 0)) := by
  intro eq
  have back := congrArg (q.push (-t) (q.move t (x 0))) eq
  rw [map_smul,q.push_velocity hm h (q.physical hm h (a.2 0).1 t).1,
    ← ContinuousLinearMap.comp_apply,← q.push_add,← q.move_add,neg_add_cancel,q.push_zero,
    ContinuousLinearMap.id_apply,show q.move 0 (x 0) = x 0 by simp [move]] at back
  obtain ⟨i,ne⟩ := a.1
  obtain ⟨mx,d,mv⟩ := q.phase_samples hm h a i
  rw [back,map_smul,q.push_velocity hm h (a.2 0).1,mx] at mv
  have e : v i = (c-d) • velocity k m E R (x i) := by
    rw [sub_smul,mv,add_sub_cancel_right]
  have zero : ∑ j, (v i j)^2 = 0 := by
    calc
      _ = (c-d) * ∑ j, velocity k m E R (x i) j * v i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [sq,← mul_assoc]
        exact congrArg (fun y : Species => y j * v i j) e
      _ = 0 := by rw [(a.2 i).2.2.2.2.1,mul_zero]
  apply ne
  funext j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg _)).mp zero j (Finset.mem_univ _))

#print axioms phase_bound
#print axioms phase_nonzero
end Model
end
end GlobalEnvZ.Variation
