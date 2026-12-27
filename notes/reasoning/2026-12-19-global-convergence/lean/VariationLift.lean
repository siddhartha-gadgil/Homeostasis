import VariationEntire
import Mathlib.Analysis.Calculus.LocalExtr.Basic
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

abbrev Bundle := Species × Covector Species

def sensitive (z : Covector Species) := ∃ v, envzCons v = 0 ∧ z v ≠ 0

def coupled (k : Nine.Rates) (m E R : ℝ) (u : Bundle) : Bundle :=
  (velocity k m E R u.1,-u.2.comp (fderiv ℝ (velocity k m E R) u.1))

namespace Model
variable (q : Model k E R (region m E R))

def liftFlow (t : ℝ) (u : Bundle) : Bundle := (q.move t u.1,q.pull u.1 u.2 t)

theorem lift_cont (t : ℝ) : Continuous (q.liftFlow t) := by
  have a : Continuous (q.move t) := continuous_iff_continuousAt.mpr fun x =>
    (q.move_diff t x).continuousAt
  have b : Continuous (q.push (-t)) :=
    q.push_regular.continuous.comp (f := fun x => (-t,x)) (by fun_prop)
  exact (a.comp continuous_fst).prodMk
    (continuous_snd.clm_comp (b.comp (a.comp continuous_fst)))

theorem lift_add (t s : ℝ) (u : Bundle) :
    q.liftFlow (t+s) u = q.liftFlow t (q.liftFlow s u) :=
  Prod.ext (q.move_add _ _ _) (q.pull_add _ _ _ _)

@[simp] theorem lift_zero (u : Bundle) : q.liftFlow 0 u = u := by
  simp [liftFlow,pull,move]

theorem lift_deriv (hm : 0 < m) (h : invariant k m E R S)
    {u : Bundle} (hu : u.1 ∈ S) :
    HasDerivAt (fun t => q.liftFlow t u) (coupled k m E R u) 0 := by
  have d := ((q.physical hm h hu 0).2).prodMk (q.pull_deriv hm h hu u.2 0)
  change HasDerivAt (fun t => q.liftFlow t u) (coupled k m E R (q.liftFlow 0 u)) 0 at d
  rwa [q.lift_zero] at d

def hull (u : Bundle) := closure (range (fun t => q.liftFlow t u))

theorem origin (u : Bundle) : u ∈ q.hull u :=
  subset_closure ⟨0,q.lift_zero u⟩

theorem stays (u : Bundle) {v : Bundle} (hv : v ∈ q.hull u) (t : ℝ) :
    q.liftFlow t v ∈ q.hull u := by
  apply closure_minimal (s := range (fun s => q.liftFlow s u))
    (t := q.liftFlow t ⁻¹' q.hull u) _ (isClosed_closure.preimage (q.lift_cont t)) hv
  rintro _ ⟨s,rfl⟩
  exact subset_closure ⟨t+s,q.lift_add t s u⟩

#print axioms stays

theorem compact_hull (hm : 0 < m) (h : invariant k m E R S)
    {x : ℤ → Species} {z : ℤ → Covector Species} (a : q.Adjoint S x z) :
    IsCompact (q.hull (x 0,z 0)) ∧
      ∀ u ∈ q.hull (x 0,z 0), u.1 ∈ S ∧ u.2 (velocity k m E R u.1) = 0 := by
  obtain ⟨hx,_,_,ortho,_⟩ := a.2 0
  have p := q.physical hm h hx
  obtain ⟨B,b⟩ := q.pull_bound h.1.compact a (fun t => (p t).1)
  let K : Set Bundle := (S ×ˢ closedBall 0 B) ∩ {u | u.2 (velocity k m E R u.1) = 0}
  have cv : Continuous (velocity k m E R) :=
    (smooth k E R).continuous.snd.comp (f := fun x : Species => (m,x))
      (continuous_const.prodMk continuous_id)
  have kc : IsCompact K :=
    (h.1.compact.prod (isCompact_closedBall _ _)).inter_right
      (isClosed_eq (continuous_snd.clm_apply (cv.comp continuous_fst)) continuous_const)
  have sub : q.hull (x 0,z 0) ⊆ K := by
    apply closure_minimal _ kc.isClosed
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨(p t).1,mem_closedBall.mpr (by rw [dist_zero_right]; exact b t)⟩,
      q.pull_orthogonal hm h hx ortho t⟩
  exact ⟨kc.of_isClosed_subset isClosed_closure sub,fun u hu => ⟨(sub hu).1.1,(sub hu).2⟩⟩

#print axioms compact_hull

end Model
end
end GlobalEnvZ.Variation
