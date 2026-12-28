import NetSlowCoreBoundaryRimWitness
import VariationSeparate
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Occupation
open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] (a : ℝ → X)

def upper : Set C(X,ℝ) := {g | ∃ f : ℝ → ℝ, ∃ B : ℝ, ∀ t ≥ 0,
  HasDerivAt f (g (a t)) t ∧ f t ≤ B}

omit [CompactSpace X] in
theorem cone : Convex ℝ (upper a) := by
  rintro g ⟨f,B,h⟩ g' ⟨f',B',h'⟩ c d hc hd _
  refine ⟨fun t => c * f t + d * f' t,c * B + d * B',fun t ht => ?_⟩
  exact ⟨((h t ht).1.const_mul c).add ((h' t ht).1.const_mul d),
    add_le_add (mul_le_mul_of_nonneg_left (h t ht).2 hc)
      (mul_le_mul_of_nonneg_left (h' t ht).2 hd)⟩

theorem excludes {g : C(X,ℝ)} (hg : g ∈ upper a) (pos : ∀ x, 0 < g x) : False := by
  obtain ⟨f,B,h⟩ := hg
  obtain ⟨x,_,mn⟩ := isCompact_univ.exists_isMinOn ⟨a 0,mem_univ _⟩ g.continuous.continuousOn
  let u := fun t => f t - g x * t
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (g (a t) - g x) t := by
    simpa only [mul_one] using! (h t ht).1.sub ((hasDerivAt_id' t).const_mul (g x))
  have mono : MonotoneOn u (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(d t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (mn (mem_univ _))
  obtain ⟨t,ht⟩ := exists_gt (max 0 ((B-f 0)/g x))
  obtain ⟨hp,hq⟩ := max_lt_iff.mp ht
  have y := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hp.le) hp.le
  have z := (div_lt_iff₀ (pos x)).mp hq
  dsimp [u] at y
  nlinarith [(h t hp.le).2]

end Occupation
#print axioms Occupation.excludes
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
