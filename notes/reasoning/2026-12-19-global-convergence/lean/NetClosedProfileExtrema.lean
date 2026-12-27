import NetClosedProfile
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition

theorem extrema (hk : ∀ j, 0 < k j) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k 0 E R p) (tx : envzCons p = ![E,R])
    (f : Species → ℝ) (cf : Continuous f)
    (step : ∀ x ∈ pool E R, 0 < x 4 → x ≠ p →
      ∀ g : ℝ → Species, g 0 = x → HasDerivAt g (velocity k 0 E R x) 0 →
      ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun t => f (g t)) d 0) :
    Chemical.Stable k 0 E R p := by
  have hat : Critical.Attractor k 0 E R p := by
    intro S hs hw x hx
    have strict (y : Species) (hy : y ∈ S)
        (ext : IsMaxOn f S y ∨ IsMinOn f S y) : y = p := by
      by_contra ne
      obtain ⟨g,hg,cl,dg⟩ := hs.lift y hy
      have a := dg 0
      rw [hg] at a
      obtain ⟨d,neg,der⟩ := step y ⟨hs.nonneg y hy,hs.totals y hy⟩
        (free hk he hr hs hy (hw rfl y hy)) ne g hg a
      apply neg.ne
      rcases ext with h|h
      · have u : IsLocalMax (fun t => f (g t)) 0 := by
          apply Eventually.of_forall
          intro t
          dsimp only
          rw [hg]
          exact h (cl t)
        exact u.hasDerivAt_eq_zero der
      have u : IsLocalMin (fun t => f (g t)) 0 := by
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [hg]
        exact h (cl t)
      exact u.hasDerivAt_eq_zero der
    obtain ⟨a,ha,ma⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ cf.continuousOn
    obtain ⟨b,hb,mb⟩ := hs.compact.exists_isMinOn ⟨x,hx⟩ cf.continuousOn
    have ab := (strict a ha (.inl ma)).trans (strict b hb (.inr mb)).symm
    subst b
    exact strict x hx (.inl (fun y hy => le_trans (show f y ≤ f a from ma hy) (show f a ≤ f x from mb hx)))
  have ht : 0 = (0:ℝ) → Growth.Y k < R := by
    intro _
    have h : p 6 = Growth.Y k := (closed_balances k E R p hk hp).1
    have t := congrFun tx 1
    simp [envzCons] at t
    linarith only [h,t,hp.1 4,hp.1 5,hp.1 7]
  have hu := Critical.uniform hk le_rfl he hr ht p hat
  refine ⟨?_,hu,Critical.stable hk le_rfl he hr ht p hat hp tx⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

#print axioms extrema
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
