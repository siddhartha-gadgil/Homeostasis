import VariationArea
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

abbrev Pair := Species × Species

def AreaTest (k : Nine.Rates) (m E R : ℝ) (F : Pair → ℝ) :=
  Continuous F ∧ (∀ x, F (x,0) = 0) ∧
  ∀ x v (c : ℝ), F (x,v - c • velocity k m E R x) = F (x,v)

namespace Model
variable (q : Model k E R (region m E R))

def tangentFlow (t : ℝ) (u : Pair) : Pair := (q.move t u.1,q.push t u.1 u.2)

theorem tangentFlow_cont (t : ℝ) : Continuous (q.tangentFlow t) := by
  have c : Continuous (fun u : Pair => (t,u.1)) := continuous_const.prodMk continuous_fst
  exact (q.move_regular.continuous.comp c).prodMk
    ((q.push_regular.continuous.comp c).clm_apply continuous_snd)

theorem peak_on (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {x v : ℤ → Species} {τ : ℤ → ℝ} (a : q.NormalChain S x v τ)
    {F : Pair → ℝ} (hf : Continuous F ∧ (∀ x, F (x,0) = 0) ∧
      ∀ x ∈ S, ∀ v (c : ℝ), F (x,v - c • velocity k m E R x) = F (x,v)) :
    ∃ u : Pair, u.1 ∈ S ∧ envzCons u.2 = 0 ∧ (∀ c : ℝ, u.2 ≠ c • velocity k m E R u.1) ∧
      ∀ t : ℝ, F (q.tangentFlow t u)^2 ≤ F u^2 := by
  have hx := (a.2 0).1
  have hv := q.class_tangent hk hm he hr h no a 0
  let y := fun t => q.move t (x 0)
  let w := fun t => q.push t (x 0) (v 0)
  let f := velocity k m E R
  have mem (t) : y t ∈ S := (q.physical hm h hx t).1
  have mass (t) : envzCons (f (y t)) = 0 := by
    let C := envzCons.toContinuousLinearMap
    have d := C.hasFDerivAt.comp_hasDerivAt t (q.physical hm h hx t).2
    have e : C ∘ y = fun _ => ![E,R] := funext fun s => h.1.totals _ (mem s)
    change HasDerivAt (C ∘ y) (C (f (y t))) t at d
    rw [e] at d
    exact d.unique (hasDerivAt_const _ _)
  obtain ⟨B,b⟩ := q.phase_bound hm h a
  choose c hc using b
  let r : ℝ → Pair := fun s => (y s,w s - c s • f (y s))
  have sub : range r ⊆ S ×ˢ closedBall 0 B := by
    rintro _ ⟨s,rfl⟩
    exact ⟨mem s,mem_closedBall_zero_iff.mpr (hc s)⟩
  have compact := (h.1.compact.prod (isCompact_closedBall (0:Species) B))
  obtain ⟨u,hu,mx⟩ := (compact.of_isClosed_subset isClosed_closure
    (closure_minimal sub compact.isClosed)).exists_isMaxOn
      ⟨r 0,subset_closure (mem_range_self _)⟩ (hf.1.pow 2).continuousOn
  have bound (s : ℝ) : F (y s,w s)^2 ≤ F u^2 := by
    rw [← hf.2.2 _ (mem s) _ (c s)]
    exact mx (subset_closure (mem_range_self s))
  by_cases zero : F u = 0
  · refine ⟨(x 0,v 0),hx,hv,?_,fun t => ?_⟩
    · simpa [move] using q.phase_nonzero hm h a 0
    have z : F (q.tangentFlow t (x 0,v 0))^2 ≤ F u^2 := bound t
    exact z.trans (by rw [zero]; simp [sq_nonneg])
  have totals : closure (range r) ⊆ {p : Pair | envzCons p.2 = 0} := by
    apply closure_minimal _ (isClosed_eq
      (envzCons.continuous_of_finiteDimensional.comp continuous_snd) continuous_const)
    rintro _ ⟨s,rfl⟩
    change envzCons (w s - c s • f (y s)) = 0
    rw [map_sub,map_smul,mass,smul_zero,sub_zero]
    exact q.preserve hk hm he hr h no hx hv s
  refine ⟨u,(closure_minimal sub compact.isClosed hu).1,totals hu,?_,fun t => ?_⟩
  · intro d e
    have z := hf.2.2 u.1 (closure_minimal sub compact.isClosed hu).1 u.2 d
    rw [← e,sub_self,hf.2.1] at z
    exact zero z.symm
  have all : closure (range r) ⊆ {p : Pair | F (q.tangentFlow t p)^2 ≤ F u^2} := by
    apply closure_minimal _ (isClosed_le ((hf.1.comp (q.tangentFlow_cont t)).pow 2) continuous_const)
    rintro _ ⟨s,rfl⟩
    change F (q.move t (y s),q.push t (y s) (w s - c s • f (y s)))^2 ≤ _
    unfold f
    rw [map_sub,map_smul,q.push_velocity hm h (mem s),hf.2.2 _ (q.physical hm h (mem s) t).1]
    simpa only [y,w,q.move_add,q.push_add,ContinuousLinearMap.comp_apply] using bound (t+s)
  exact all hu

theorem peak (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {x v : ℤ → Species} {τ : ℤ → ℝ} (a : q.NormalChain S x v τ)
    {F : Pair → ℝ} (hf : AreaTest k m E R F) :
    ∃ u : Pair, u.1 ∈ S ∧ envzCons u.2 = 0 ∧ (∀ c : ℝ, u.2 ≠ c • velocity k m E R u.1) ∧
      ∀ t : ℝ, F (q.tangentFlow t u)^2 ≤ F u^2 := by
  exact q.peak_on hk hm he hr h no a ⟨hf.1,hf.2.1,fun x _ => hf.2.2 x⟩

#print axioms peak_on
#print axioms peak
end Model
end
end GlobalEnvZ.Variation
