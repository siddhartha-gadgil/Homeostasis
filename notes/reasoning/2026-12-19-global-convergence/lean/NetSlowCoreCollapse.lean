import NetSlowCoreProjection
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}

open Critical.Cut

-- The turning-point argument of Cut.collapse with an arbitrary Lipschitz graph.
theorem turning {L : ℝ} (hS : Core k m E R S)
    (proj : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |x i-y i| ≤ L*|Cut.total x-Cut.total y|)
    (x : Species) (hx : x ∈ S) (hext : IsMinOn Cut.total S x ∨ IsMaxOn Cut.total S x) :
    velocity k m E R x = 0 := by
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x hx
  have hd := dg 0
  rw [hg] at hd
  have ht : Cut.total (velocity k m E R x) = 0 := by
    rcases hext with h|h
    · have hh : IsLocalMin (fun t => Cut.total (g t)) 0 := by
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [hg]
        exact h (hcl t)
      exact hh.hasDerivAt_eq_zero (total_deriv hd)
    have hh : IsLocalMax (fun t => Cut.total (g t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg]
      exact h (hcl t)
    exact hh.hasDerivAt_eq_zero (total_deriv hd)
  funext i
  exact flat (hasDerivAt_pi.mp hd i) (total_deriv hd)
    (fun t => proj _ (hcl t) _ (hcl 0) i) ht

theorem collapse (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    {L : ℝ} (hS : Core k m E R S)
    (proj : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |x i-y i| ≤ L*|Cut.total x-Cut.total y|)
    (hclosed : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) : S.Subsingleton := by
  intro x hx y hz
  have hsteady (u) (hu : u ∈ S) (he : IsMinOn Cut.total S u ∨ IsMaxOn Cut.total S u) :=
    interior hk hE hR hm u (hS.totals u hu) (hS.nonneg u hu) (fun h => hclosed h u hu)
      (SlowCore.turning hS proj u hu he)
  have cont : Continuous Cut.total := by unfold Cut.total; fun_prop
  obtain ⟨u,hu,hmin⟩ := hS.compact.exists_isMinOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨v,hv,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  have hu' := hsteady u hu (Or.inl hmin)
  have hv' := hsteady v hv (Or.inr hmax)
  have huv : u = v := by
    rcases hm.eq_or_lt with he|he
    · subst m
      exact closed_unique k E R hk u v hu' hv' (hS.totals _ hu) (hS.totals _ hv)
    exact (Growth.unique_equilibrium hk he hE hR).unique hu' hv'
  subst v
  have ht : Cut.total x = Cut.total y := le_antisymm ((hmax hx).trans (hmin hz))
    ((hmax hz).trans (hmin hx))
  funext i
  have h := proj x hx y hz i
  rw [ht,sub_self,abs_zero,mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

set_option maxHeartbeats 1000000 in
theorem graph (hs : Core k m E R S) (hm : 0 ≤ m) (pq : 0 < q)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pw : 0 < w)
    (h : ∀ x ∈ S, ∀ p ∈ S, Forces k m E R b g d f w t q x p)
    (x : Species) (hx : x ∈ S) (y : Species) (hy : y ∈ S) (i : Fin 8) :
    |x i-y i| ≤ (1+|t|/b+|t|/w)*|Cut.total x-Cut.total y| := by
  have l := SlowCore.projection hs hm pq pb pg pd pf pw h hx hy
  unfold spanW at l
  rw [abs_mul t,Cut.total_sub,max_le_iff] at l
  have a := (sandwich pb pg pd pf (x-y)).1.trans l.1
  have c := l.2
  rw [abs_mul,abs_of_pos pw,Pi.sub_apply] at c
  have ca : size (x-y) ≤ |t|/b*|Cut.total x-Cut.total y| := by
    rwa [div_mul_eq_mul_div,le_div_iff₀ pb,mul_comm (size _)]
  have cc : |x 5-y 5| ≤ |t|/w*|Cut.total x-Cut.total y| := by
    rwa [div_mul_eq_mul_div,le_div_iff₀ pw,mul_comm |x 5-y 5|]
  apply le_trans _ (show |Cut.total x-Cut.total y|+size (x-y)+|x 5-y 5| ≤ _ by
    rw [add_mul,add_mul,one_mul]
    gcongr)
  have e (z : Species) (hz : z ∈ S) : z 0+z 1+z 2+z 3+z 5+z 7 = E :=
    congrFun (hs.totals z hz) 0
  have r (z : Species) (hz : z ∈ S) : z 4+z 5+z 6+z 7 = R :=
    congrFun (hs.totals z hz) 1
  have v (j : Fin 8) := abs_le.mp (le_refl |x j-y j|)
  have u := abs_le.mp (le_refl |Cut.total x-Cut.total y|)
  simp only [size,Pi.sub_apply,Cut.total] at u ⊢
  fin_cases i <;> simp <;> try positivity
  all_goals apply abs_le.mpr; constructor <;>
    linarith only [v 0,v 1,v 2,v 5,v 7,u,e x hx,e y hy,r x hx,r y hy]

#print axioms graph
#print axioms collapse
end SlowCore
end
end GlobalEnvZ.Crossing.Net
