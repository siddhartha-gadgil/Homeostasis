import NetSlowCoreCorrector
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

theorem strict_core {G : Species → ℝ} (hs : Core k m E R S) (cg : ContinuousOn G S)
    (dec : ∀ u ∈ S, u ≠ v → ∀ x : ℝ → Species, x 0 = u → HasDerivAt x (velocity k m E R u) 0 →
      ∃ d, HasDerivAt (fun t => G (x t)) d 0 ∧ d < 0) : S.Subsingleton := by
  have hit (u) (hu : u ∈ S) (ext : IsMinOn G S u ∨ IsMaxOn G S u) : u = v := by
    by_contra ne
    obtain ⟨x,hx,mem,dx⟩ := hs.lift u hu
    obtain ⟨d,dd,neg⟩ := dec u hu ne x hx (by simpa only [hx] using dx 0)
    apply neg.ne
    rcases ext with low|high
    · have l : IsLocalMin (fun t => G (x t)) 0 := by
        apply Eventually.of_forall
        intro t
        simp only [hx]
        exact low (mem t)
      exact l.hasDerivAt_eq_zero dd
    have l : IsLocalMax (fun t => G (x t)) 0 := by
      apply Eventually.of_forall
      intro t
      simp only [hx]
      exact high (mem t)
    exact l.hasDerivAt_eq_zero dd
  intro i hi j hj
  obtain ⟨a,ha,lo⟩ := hs.compact.exists_isMinOn ⟨i,hi⟩ cg
  obtain ⟨b,hb,up⟩ := hs.compact.exists_isMaxOn ⟨j,hj⟩ cg
  have ab := (hit a ha (.inl lo)).trans (hit b hb (.inr up)).symm
  subst b
  have all (p) (hp : p ∈ S) : p = v :=
    hit p hp (.inl (by intro q h; exact le_trans (show G p ≤ G a from up hp) (show G a ≤ G q from lo h)))
  exact (all i hi).trans (all j hj).symm

theorem storage_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (test : ∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      ∃ ε L : ℝ, 0 ≤ L ∧ ∀ u ∈ S, 0 < v 6+(u-v) 6 ∧ 0 < shifted v (u-v) ∧
        (u ≠ v → budget k m E R ε L v u < 0)) :
    Cut.ClassGlobal k m E R := by
  apply Cut.class_global hk he hr hm hy
  intro S hs hw
  obtain ⟨ε,L,pl,cert⟩ := test S hs hw
  obtain ⟨F,cf,run⟩ := corrector hk hm hv eq pl ε
  apply strict_core (v := v) (G := adjusted k ε L v F) hs
  · intro u hu
    obtain ⟨py,ps,-⟩ := cert u hu
    apply ContinuousAt.continuousWithinAt
    unfold adjusted storage chain outputStore entropy mobile shifted Cut.total
    fun_prop (disch := first | exact py.ne' | exact ps.ne' | norm_num)
  intro u hu ne x hx dx
  obtain ⟨py,ps,lt⟩ := cert u hu
  obtain ⟨d,dd,bd⟩ := run u ⟨hs.nonneg u hu,hs.totals u hu⟩ py ps x hx dx
  exact ⟨d,dd,bd.trans_lt (lt ne)⟩

#print axioms storage_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
