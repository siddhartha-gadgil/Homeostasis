import NetSlowCoreBoundaryLaw
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open MeasureTheory Sensor
variable {D : Set Robust.Params} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
  {φ : ℝ → C(pool E R,pool E R)}

def cost (i : Fin 8) (a : ℝ) (x : pool E R) := (x.val i-a)^2

theorem spread (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ e > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
        {φ : ℝ → C(pool E R,pool E R)}, (k,m,E,R) ∈ D → Law k m μ φ →
        ∀ᵐ x ∂μ, velocity k m E R x.val ≠ 0 →
          ∀ i a, e ≤ cost i a x + ∑ t ∈ T, cost i a (φ t x) := by
  obtain ⟨T,nt,e,pe,test⟩ := uniform_readings hc hv
  refine ⟨T,nt,e^2/2,by positivity,?_⟩
  intro k m E R μ inst φ hd g
  filter_upwards [g.returns] with x hx n i a
  obtain ⟨z,p,h,o⟩ := g.witness (hv _ hd) x hx n
  have late := (test hd h.super h.pos h.total h.start h.deriv)
  let A := {y : pool E R | e^2/2 ≤ cost i a y + ∑ t ∈ T, cost i a (φ t y)}
  have cl : IsClosed A := by
    apply isClosed_le continuous_const
    have c : Continuous (cost (E := E) (R := R) i a) :=
      (((continuous_apply i).comp continuous_subtypeVal).sub continuous_const).pow 2
    exact c.add (continuous_finsetSum T fun t _ => c.comp (φ t).continuous)
  apply cl.mem_of_mapClusterPt hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually late] with j hj
  have l := mt (hj i).mpr h.miss
  push Not at l
  obtain ⟨t,ht,lt⟩ := l
  have r : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  rw [o _ (add_nonneg r (nt t ht)),o _ r,g.add _ r _ (nt t ht),Real.dist_eq] at lt
  let y := φ j x
  have b : e^2 < ((φ t y).val i-y.val i)^2 := by
    rw [← sq_abs ((φ t y).val i-y.val i)]
    exact pow_lt_pow_left₀ lt pe.le (by decide)
  have u : cost i a (φ t y) ≤ ∑ s ∈ T, cost i a (φ s y) :=
    Finset.single_le_sum (f := fun s => cost i a (φ s y)) (fun _ _ => sq_nonneg _) ht
  change e^2/2 ≤ cost i a y + ∑ s ∈ T, cost i a (φ s y)
  apply le_trans _ (add_le_add le_rfl u)
  unfold cost
  linarith only [b,sq_nonneg ((φ t y).val i+y.val i-2*a)]

end Eight
#print axioms Eight.spread
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
