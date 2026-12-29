import NetSlowCoreBoundaryBand
import LeanTheory.Design.EnvZAssayScaling

/-! Uniform threshold asymptotics for the actual limits of trajectories. -/
namespace LeanTheory.CRN.Design.Growth.Boxes
open Filter Topology Phase
open GlobalEnvZ.Crossing.Net.SlowCore.Boundary
noncomputable section

def attracts (t : ℝ) (p : Params) :=
  Critical.Cut.ClassGlobal p.2.1 (t^2) p.2.2 (Y p.2.1 + t*p.1)

theorem nearby_attraction {k : Rates} {E : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (d : ℝ) :
    ∀ᶠ p in 𝓝 ((0,d,k,E) : Domain), 0 < p.1 → attracts p.1 p.2 := by
  let base : Domain := (0,d,k,E)
  let R := fun p : Domain => Y p.2.2.1 + p.1*p.2.1
  have cy : ContinuousAt (fun p : Domain => Y p.2.2.1) base :=
    (setpoint_cont hk).comp (f := fun p : Domain => p.2.2.1) (x := base) (by fun_prop)
  have cr : ContinuousAt R base := by unfold R; fun_prop
  have pr : 0 < R base := by simpa [R,base] using Y_pos hk
  let f := fun p : Domain => (p.2.2.1,p.1^2,p.2.2.2,R p)
  have cf : ContinuousAt f base := by unfold f; fun_prop
  have ev : ∀ᶠ p in 𝓝 (f base), safe p := by
    simpa [f,R,base] using moving_global hk he (Y_pos hk) le_rfl
  filter_upwards [nearby hk he d,cf.eventually ev,cr.eventually (lt_mem_nhds pr)] with p h g r ht
  exact g ⟨h.1,sq_nonneg _,h.2,r⟩ (fun hz => ((pow_ne_zero 2 ht.ne') hz).elim)

/-- A single neighborhood in the square root of dilution works over the
compact parameter set. The convergence time need not be uniform. -/
theorem assay_prediction {S : Set Params} (hs : IsCompact S) (hv : ∀ p ∈ S, valid p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ p ∈ S,
      let k := p.2.1
      let E := p.2.2
      let d := p.1
      let I := Y k+t*d
      let w := root (K k E) d
      ∃ x, PositiveSteady k (t^2) E I x ∧
        |x 7-t*share k E*(d+w)| ≤ C*t^2 ∧
        |I-(x 6+x 7)-t*(1-share k E)*(d+w)| ≤ C*t^2 ∧
        ∀ z : ℝ → Fin 8 → ℝ, 0 ≤ z 0 →
          (∀ s, 0 ≤ s → HasDerivAt z (velocity k (t^2) E I (z s)) s) →
          Tendsto z atTop (𝓝 x) := by
  obtain ⟨_,_,ha⟩ := uniformize (X := Params) (P := fun _ t p => attracts t p)
    hs (fun _ _ h => h) (fun p h => ⟨0,le_rfl,nearby_attraction (hv p h).1 (hv p h).2 p.1⟩)
  obtain ⟨C,hc,hb⟩ := compact_assay hs hv
  refine ⟨C,hc,?_⟩
  filter_upwards [ha,hb] with t a b ht p hp
  obtain ⟨x,hx,h1,h2⟩ := b ht p hp
  obtain ⟨z,hz,tot,lim,_⟩ := a ht p hp
  have hm : 0 < t^2 := by positivity
  have hi : 0 < Y p.2.1+t*p.1 := by
    have eq : z 4+z 5+z 6+z 7 = Y p.2.1+t*p.1 := congrFun tot 1
    rw [← eq]
    exact add_pos (add_pos (add_pos (hz.1 4) (hz.1 5)) (hz.1 6)) (hz.1 7)
  have e := (unique_equilibrium (hv p hp).1 hm (hv p hp).2 hi).unique hx hz
  subst z
  exact ⟨x,hx,h1,h2,fun y n v => lim y ⟨n,fun h => (hm.ne' h).elim⟩ v⟩

#print axioms assay_prediction
end
end LeanTheory.CRN.Design.Growth.Boxes
