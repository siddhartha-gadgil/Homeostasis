import VariationAreaBase
import VariationBinding
import FlatLimit
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

theorem moving (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0) :
    ∃ x ∈ S, Total.output (velocity k m E R x) ≠ 0 := by
  by_contra! flat
  obtain ⟨x,hx⟩ := h.2
  let T := S ∩ {y | Total.output y = Total.output x}
  have mem : x ∈ T := ⟨hx,rfl⟩
  have a : invariant k m E R T := by
    refine ⟨⟨h.1.compact.inter_right (isClosed_eq Flat.total.continuous continuous_const),
      fun y hy => h.1.totals _ hy.1,fun y hy => h.1.nonneg _ hy.1,?_⟩,x,mem⟩
    intro y hy
    obtain ⟨g,hg,mg,dg⟩ := h.1.lift y hy.1
    refine ⟨g,hg,fun t => ⟨mg t,?_⟩,dg⟩
    have d (s : ℝ) : HasDerivAt (fun r => Total.output (g r)) 0 s := by
      rw [← flat _ (mg s)]
      exact Flat.total.deriv (dg s)
    have e : Total.output (g t) = Total.output (g 0) :=
      is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) t 0
    rw [hg] at e
    exact e.trans hy.2
  have one := Total.constant (of_core a.1 a.2) hk hm he (y := Total.output x) (fun _ hy => hy.2)
  obtain ⟨g,hg,mg,dg⟩ := a.1.lift _ mem
  have eq : g = fun _ => x := funext fun s => one (mg s) mem
  have z := dg 0
  rw [hg,eq] at z
  exact no _ hx (z.unique (hasDerivAt_const _ _))

def read (f w : Species) (i : Fin 8) := Total.output f * w i - f i * Total.output w

theorem pooled (x v : Species) :
    Total.output (fderiv ℝ (velocity k m E R) x v) =
      k 7 * v 5 - k 10 * v 7 - m * Total.output v := by
  rw [Binding.jac]
  simp only [Total.output,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  open Binding in
    simp [linear,Z,A,T,H,C,U]
  ring

#print axioms moving
#print axioms pooled
end Transverse
end
end GlobalEnvZ.Variation
