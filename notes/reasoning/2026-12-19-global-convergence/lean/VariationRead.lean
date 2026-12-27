import VariationPool
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory
namespace Transverse

open Binding
theorem rows (x v : Species) (h : v 6 = 0) (j : v 7 = 0) (a : v 5 = 0) :
    let J := fderiv ℝ (velocity k m E R) x v
    J 7 = k 8 * (x 6 * v 0) ∧
    J 0 = k 1 * v 1 - (k 0 + m + k 8*x 6)*v 0 ∧
    J 1 = k 0 * v 0 + k 3 * v 2 - (k 1 + k 2 + m)*v 1 := by
  rw [jac]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp [linear,Z,A,T,H,C,U,h,j,a]
  constructor <;> ring

theorem hidden_zero (hk : ∀ i, 0 < k i)
    {x v : ℝ → Species} (pos : ∀ t, 0 < x t 6) (mass : envzCons (v 0) = 0)
    (d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt v (fderiv ℝ (velocity k m E R) (x t) (v t)) t)
    (hide : ∀ᶠ t in 𝓝 (0:ℝ), v t 5 = 0 ∧ v t 6 = 0 ∧ v t 7 = 0) : v 0 = 0 := by
  let J := fun t => fderiv ℝ (velocity k m E R) (x t) (v t)
  have dz (i : Fin 8) (z : ∀ᶠ t in 𝓝 (0:ℝ), v t i = 0) :
      ∀ᶠ t in 𝓝 (0:ℝ), J t i = 0 := by
    filter_upwards [d,eventually_eventually_nhds.mpr z] with t dt ht
    exact (hasDerivAt_pi.mp dt i).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ht)
  have r := hide.mono fun t ht => rows (k := k) (m := m) (E := E) (R := R)
    (x t) (v t) ht.2.1 ht.2.2 ht.1
  have a : ∀ᶠ t in 𝓝 (0:ℝ), v t 0 = 0 := by
    filter_upwards [r,dz 7 (hide.mono fun _ h => h.2.2)] with t rt ht
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (rt.1.symm.trans ht)).resolve_left (hk 8).ne')).resolve_left
      (pos t).ne'
  have b : ∀ᶠ t in 𝓝 (0:ℝ), v t 1 = 0 := by
    filter_upwards [r,a,dz 0 a] with t rt at' ht
    have e := rt.2.1.symm.trans ht
    rw [at',mul_zero,sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (hk 1).ne'
  have c := r.self_of_nhds.2.2.symm.trans (dz 1 b).self_of_nhds
  rw [a.self_of_nhds,b.self_of_nhds,mul_zero,zero_add,mul_zero,sub_zero] at c
  have z := (mul_eq_zero.mp c).resolve_left (hk 3).ne'
  obtain ⟨h5,h6,h7⟩ := hide.self_of_nhds
  have e : v 0 0 + v 0 1 + v 0 2 + v 0 3 + v 0 5 + v 0 7 = 0 := congrFun mass 0
  have f : v 0 4 + v 0 5 + v 0 6 + v 0 7 = 0 := congrFun mass 1
  funext i
  fin_cases i <;> norm_num <;> linarith only [a.self_of_nhds,b.self_of_nhds,z,h5,h6,h7,e,f]

#print axioms hidden_zero
end Transverse
end
end GlobalEnvZ.Variation
