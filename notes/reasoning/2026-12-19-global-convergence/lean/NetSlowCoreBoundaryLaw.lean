import NetSlowCoreBoundaryReturn
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open MeasureTheory Sensor
variable {D : Set Robust.Params} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
  {φ : ℝ → C(pool E R,pool E R)}

structure Law (k : Nine.Rates) (m : ℝ) (μ : Measure (pool E R))
    (φ : ℝ → C(pool E R,pool E R)) : Prop where
  initial : ∀ x, φ 0 x = x
  add : ∀ t ≥ 0, ∀ u ≥ 0, ∀ x, φ (t+u) x = φ u (φ t x)
  path : ∀ x, ∃ z, Orbit k m E R z ∧ ∀ t ≥ 0, z t = (φ t x).val
  invariant : ∀ t ≥ 0, MeasurePreserving (φ t) μ μ

theorem Law.returns (g : Law k m μ φ) :
    ∀ᵐ x ∂μ, MapClusterPt x atTop (fun n : ℕ => φ n x) := by
  filter_upwards [(g.invariant 1 zero_le_one).conservative.ae_frequently_mem_of_mem_nhds]
    with x hx
  have eq (n : ℕ) : φ n x = (φ 1)^[n] x := by
    induction n with
    | zero => simp [g.initial]
    | succ n ih =>
      rw [Nat.cast_succ,g.add n (by positivity) 1 zero_le_one,ih,Function.iterate_succ_apply']
  exact mapClusterPt_iff_frequently.mpr fun s hs =>
    (hx s hs).mono (fun n hn => by rwa [eq])

omit [IsProbabilityMeasure μ] in
theorem Law.witness (g : Law k m μ φ) (legal : legal (k,m,E,R)) (x : pool E R)
    (recurs : MapClusterPt x atTop (fun n : ℕ => φ n x))
    (n : velocity k m E R x.val ≠ 0) :
    ∃ z p, Failure k m E R p z ∧ ∀ t ≥ 0, z t = (φ t x).val := by
  obtain ⟨z,o,h⟩ := g.path x
  have a : z 0 = x.val := by rw [h 0 le_rfl,g.initial]
  have r : MapClusterPt (z 0) atTop z := by
    rw [a]
    apply MapClusterPt.of_comp tendsto_natCast_atTop_atTop
    apply mapClusterPt_iff_frequently.mpr
    intro s hs
    have l := recurs.frequently (continuous_subtypeVal.continuousAt.preimage_mem_nhds hs)
    exact l.mono fun i hi => by rw [Function.comp_apply,h i (by positivity)]; exact hi
  obtain ⟨p,b⟩ := recurrent legal.1 legal.2.1 legal.2.2.1 legal.2.2.2 o r (by rwa [a])
  exact ⟨z,p,b,h⟩

end Eight
#print axioms Eight.Law.witness
#print axioms Eight.Law.returns
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
