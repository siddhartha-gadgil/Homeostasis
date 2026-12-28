import NetSlowCoreAxisPairGraph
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

variable {e h Y P U s : ℝ}


open Critical.Copy
variable {ν δ : ℝ}

theorem pair_collapse (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (test : PairTest k m E p ν B d S) (hS : Core k m E R S)
    (contract : TimeContracts k ε) (sp : p ≤ ε) (sd : d ≤ ε)
    (hb : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) : S.Subsingleton := by
  intro x hx y hz
  have hsteady (u) (hu : u ∈ S) (he : IsMinOn (Copy.D k) S u ∨ IsMaxOn (Copy.D k) S u) :
      Growth.PositiveSteady k m E R u := by
    apply interior hk hE hR hm u (hS.totals u hu) (hS.nonneg u hu) (fun h => hb h u hu)
    obtain ⟨g,hg,hcl,dg⟩ := hS.lift u hu
    have hd := dg 0
    rw [hg] at hd
    obtain ⟨hD,hL⟩ := Copy.derivatives k hd
    have hs : Copy.D k (velocity k m E R u) = 0 := by
      rcases he with h|h
      · have hh : IsLocalMin (fun t => Copy.D k (g t)) 0 := by
          apply Eventually.of_forall
          intro t
          dsimp only
          rw [hg]
          exact h (hcl t)
        exact hh.hasDerivAt_eq_zero hD
      have hh : IsLocalMax (fun t => Copy.D k (g t)) 0 := by
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [hg]
        exact h (hcl t)
      exact hh.hasDerivAt_eq_zero hD
    apply Copy.zero hk _ (velocity_totals k m E R u (hS.totals _ hu)) _ hs
    intro i j
    apply sub_eq_zero.mp
    have hl : HasDerivAt (fun t => Copy.span k (g t) i j) (Copy.span k (velocity k m E R u) i j) 0 :=
      (hL i).sub (hL j)
    exact Cut.flat hl hD (fun t => pair_projection test hk hm hS contract sp sd _ _ (hcl t) (hcl 0) i j) hs
  have cont : Continuous (Copy.D k) := by unfold Copy.D Cut.total Copy.H Copy.A Copy.Z Copy.T; fun_prop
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
  have ht : Copy.D k x = Copy.D k y := le_antisymm ((hmax hx).trans (hmin hz))
    ((hmax hz).trans (hmin hx))
  apply sub_eq_zero.mp
  apply Copy.zero hk _ (by rw [map_sub,hS.totals _ hx,hS.totals _ hz,sub_self]) _
    (by rw [Copy.D_sub,ht,sub_self])
  intro i j
  have h := pair_projection test hk hm hS contract sp sd x y hx hz i j
  rw [ht,sub_self,abs_zero,mul_zero,← Copy.span_sub] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)


#print axioms pair_collapse
end
end GlobalEnvZ.Crossing.Net.SlowCore
