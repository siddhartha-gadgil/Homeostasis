import NetIntegral
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Flat Sensor

theorem obstruction (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ ε > (0:ℝ), ∀ z, Run k m E R z → ¬ Tendsto z atTop (𝓝 p) →
      ∀ A : ℝ → ℝ, ∀ C : ℝ, (∀ᶠ t in atTop, A t ≤ C) →
        ¬ (∀ᶠ t in atTop, ∃ v, HasDerivAt A v t ∧ (speed k m (z t))^2 ≤ v+ε) := by
  obtain ⟨L,pl,δ,pd,gap⟩ := circulation hk hm he hr hp
  let ε := δ/(2*L)
  have pe : 0 < ε := by unfold ε; positivity
  have eq : ε*(2*L) = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,pe,?_⟩
  intro z r bad A C cap cert
  obtain ⟨T,hT⟩ := eventually_atTop.mp (cap.and cert)
  obtain ⟨a,⟨ha,ta⟩,pa⟩ := (((gap z r bad).and (eventually_ge_atTop T)).and
    (eventually_gt_atTop 0)).exists
  let B := fun t => A t+ε*t-swept k m z t
  have db (t) (ht : t ∈ Ici a) : ∃ v, 0 ≤ v ∧ HasDerivAt B v t := by
    obtain ⟨v,hv,u⟩ := (hT t (ta.trans ht)).2
    exact ⟨_,sub_nonneg.mpr (by simpa using u),
      (hv.add ((hasDerivAt_id' t).const_mul ε)).sub (swept_deriv r (pa.trans_le ht))⟩
  have inc : MonotoneOn B (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · intro t ht
      obtain ⟨_,_,d⟩ := db t ht
      exact d.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,_,d⟩ := db t (interior_subset ht)
      exact d.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨_,u,d⟩ := db t (interior_subset ht)
    rw [d.deriv]
    exact u
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(C-A a)/δ)
  have l : a ≤ a+n*L := le_add_of_nonneg_right (by positivity)
  have step := inc (show a ∈ Ici a from mem_Ici.mpr le_rfl) (show a+n*L ∈ Ici a from l) l
  unfold B at step
  linarith only [step,ha n,(hT _ (ta.trans l)).1,
    (div_lt_iff₀ pd).mp hn,congrArg (fun q => (n:ℝ)*q) eq]

#print axioms obstruction
end
end GlobalEnvZ.Crossing.Net
