import VariationTransport
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

def Adjoint (S : Set Species) (x : ℤ → Species) (z : ℤ → Covector Species) : Prop :=
  z 0 ≠ 0 ∧ ∀ i, x i ∈ S ∧ ‖z i‖ ≤ 1 ∧ x (i+1) = (q.flow 1 (m,x i)).2 ∧
    z i (velocity k m E R (x i)) = 0 ∧
    ∀ s, z i s = z (i+1) (q.tangent (m,x i) (0,s) 1).2

theorem adjoint (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ x z, q.Adjoint S x z := by
  obtain ⟨x,v,one,all⟩ := q.cochain hk hm he hr h no stable
  have mem (i) : (m,x i) ∈ region m E R := by
    have a := (all i).1
    have b := species_bound E R _ (h.1.totals _ a) (h.1.nonneg _ a)
    exact ⟨⟨hm.le,(lt_add_one _).le⟩,b.1,fun j => (b.2 j).trans (by linarith)⟩
  have time (i) : v i (0,velocity k m E R (x i)) = 0 := by
    obtain ⟨_,_,eq,rel⟩ := all (i-1)
    simpa using q.time_zero eq (mem _) rel
  have phase (i) : v (i+1) (1,0) = 0 :=
    q.phase_zero (all i).2.2.1 (mem i) (mem _) (no _ (all i).1) (all i).2.2.2 (time i)
  let z := fun i => (v i).comp (ContinuousLinearMap.inr ℝ ℝ Species)
  refine ⟨x,z,?_,?_⟩
  · intro zero
    have hz (s : Species) : v 0 (0,s) = 0 := DFunLike.congr_fun zero s
    have e : v 0 (1,0) = 0 := by simpa using phase (-1)
    have : v 0 = 0 := by
      apply ContinuousLinearMap.ext
      rintro ⟨t,s⟩
      have a : (t,s) = t • ((1:ℝ),(0:Species)) + ((0:ℝ),s) := by
        simp [Prod.smul_mk,Prod.mk_add_mk]
      rw [a,map_add,map_smul,e,hz,smul_zero,add_zero]
      rfl
    simp [this] at one
  intro i
  obtain ⟨hx,bd,eq,rel⟩ := all i
  refine ⟨hx,?_,eq,time i,q.dual_eq eq (mem _) rel (phase i)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro s
  change ‖v i (0,s)‖ ≤ _
  apply ((v i).le_opNorm _).trans
  simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right bd (norm_nonneg s)

#print axioms adjoint

end Model
end
end GlobalEnvZ.Variation
