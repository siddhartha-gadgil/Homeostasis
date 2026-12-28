import NetSlowCoreBoundaryMinimal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical

theorem core_output (hk : ∀ i, 0 < k i) (he : 0 < E)
    (hp : Growth.PositiveSteady k 0 E R p) (tp : envzCons p = ![E,R])
    (h : Critical.Core k 0 E R S) (ne : S.Nonempty)
    (hw : ∀ x ∈ S, 0 < Critical.W k x)
    (out : p ∉ S) (hs : s ≠ 0) : ∃ x ∈ S, 0 < s*(x 6-Growth.Y k) := by
  by_contra! bad
  obtain ⟨T,sub,mi⟩ := minimal_core (S := S) ⟨h,ne⟩
  have c := mi.1.1
  have u := support_of_core c mi.1.2
  have pos := fun x hx => Critical.Core.adp hk he c x hx (hw x (sub hx))
  have cmp (x) (hx : x ∈ T) (y) (hy : y ∈ T) : s*Critical.W k y ≤ s*Critical.W k x := by
    obtain ⟨z,e,mem,d⟩ := c.lift x hx
    have der (t : ℝ) := (Critical.W_deriv (k := k) z _ t (hasDerivAt_pi.mp (d t))).const_mul s
    have mono : Antitone (fun t => s*Critical.W k (z t)) := by
      apply antitone_of_deriv_nonpos (fun t => (der t).differentiableAt)
      intro t
      rw [(der t).deriv,Critical.drift hk,zero_mul,add_zero,mul_left_comm]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (Critical.coeff hk).2.2.2 (pos _ (mem t))).le (bad _ (sub (mem t)))
    apply (isClosed_le (continuous_const.mul (Critical.continuous_W k)) continuous_const).mem_of_mapClusterPt
      (returns mi mem d y hy)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [e,Pi.mul_apply] using mono ht
  have stock (x) (hx : x ∈ T) (y) (hy : y ∈ T) : Critical.W k x = Critical.W k y :=
    mul_left_cancel₀ hs (le_antisymm (cmp y hy x hx) (cmp x hx y hy))
  have flat (x) (hx : x ∈ T) : x 6 = Growth.Y k := by
    have f := Flat.fixed_deriv u (Critical.W k)
      (fun z v d => Critical.W_deriv z v 0 (hasDerivAt_pi.mp d)) stock x hx
    rw [Critical.drift hk,zero_mul,add_zero] at f
    exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left
      (mul_pos (Critical.coeff hk).2.2.2 (pos x hx)).ne')
  obtain ⟨x,hx,eq⟩ := flat_h hk u flat stock
  apply out
  apply sub
  rcases le_total (p 7) (x 7) with a|a
  · exact closed_side hk tp hp u pos one_ne_zero (fun y hy => by rw [eq y hy,one_mul]; exact sub_nonneg.mpr a)
  exact closed_side hk tp hp u pos (s := -1) (by norm_num)
    (fun y hy => by rw [eq y hy,neg_one_mul]; exact neg_nonneg.mpr (sub_nonpos.mpr a))

#print axioms core_output
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
