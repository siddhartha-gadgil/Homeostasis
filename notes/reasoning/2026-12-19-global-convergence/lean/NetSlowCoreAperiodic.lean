import NetSlowCoreCycleTotal
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem no_returns (hk : ∀ i, 0 < k i) {lo hi : ℝ} (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
      ∀ x : ℝ → Species, (∀ t, x t ∈ S) → (∀ t, HasDerivAt x (velocity j m E R (x t)) t) →
      (∀ t, x t = x 0) ∨ Function.Injective x := by
  obtain ⟨δ,b,g,d,β,pδ,_,_,_,_,run⟩ := sign_all hk plo phi
  refine ⟨δ,pδ,?_⟩
  intro j hj eq E R m he hr hm hy low cap small S hs hw x mem dx
  by_cases good : Cut.ClassGlobal j m E R
  · exact Or.inl (fun t => global_core hj he hs hw good (mem t) (mem 0))
  obtain ⟨sgn,emb⟩ := run j hj eq E R m he hr hm hy low cap small good S hs hw
  by_cases con : ∀ t, x t = x 0
  · exact Or.inl con
  have lt (a r : ℝ) (e : x a = x r) (l : a < r) : False :=
    con (path_fixed hs mem dx (unrepeatable hj hs sgn emb mem dx l e))
  exact Or.inr (fun a r e => le_antisymm (le_of_not_gt (lt r a e.symm)) (le_of_not_gt (lt a r e)))

theorem no_periodic (hk : ∀ i, 0 < k i) {lo hi : ℝ} (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ →
      ∀ x : ℝ → Species, (∀ t, 0 ≤ x t) → (m = 0 → ∀ t, envzCons (x t) = ![E,R]) →
      (∀ t, HasDerivAt x (velocity j m E R (x t)) t) →
      ∀ T : ℝ, 0 < T → Function.Periodic x T → ∀ t, x t = x 0 := by
  obtain ⟨δ,pδ,run⟩ := no_returns hk plo phi
  refine ⟨δ,pδ,?_⟩
  intro j hj eq E R m he hr hm hy low cap small x hn con dx T pt per
  have ht : ∀ t, envzCons (x t) = ![E,R] := by
    rcases hm.eq_or_lt with h|h
    · exact con h.symm
    exact cycle_totals per pt h dx
  have hs := cyclic_core per pt hn ht dx
  by_contra nc
  have inj := (run j hj eq E R m he hr hm hy low cap small _ hs (cyclic_positive hj hs dx nc)
    x (fun t => mem_range_self _) dx).resolve_left nc
  exact (lt_add_of_pos_right (0:ℝ) pt).ne' (inj (per 0))

#print axioms no_returns
#print axioms no_periodic
end
end GlobalEnvZ.Crossing.Net.SlowCore
