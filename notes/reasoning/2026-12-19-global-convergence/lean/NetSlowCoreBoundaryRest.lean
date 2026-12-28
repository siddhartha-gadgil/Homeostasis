import NetSlowCoreBoundaryVarianceGap
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open Critical Sensor
variable {D : Set Robust.Params}

theorem at_rest (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (tp : envzCons p = ![E,R])
    (hx : x ∈ pool E R) (v : velocity k m E R x = 0) :
    x = p ∨ (m = 0 ∧ x = corner E R) := by
  by_cases bad : m = 0 ∧ x = corner E R
  · exact .inr bad
  have pos (e : m = 0) : 0 < Critical.W k x :=
    lt_of_le_of_ne (Critical.lower hk x hx.1).1 fun z =>
      bad ⟨e,W_zero hk x hx.1 hx.2 z.symm⟩
  have d (t : ℝ) (_ : 0 ≤ t) : HasDerivAt (fun _ => x) (velocity k m E R x) t := by
    rw [v]
    exact hasDerivAt_const _ _
  have l := Eight.limit (z := fun _ => x) (i := 1) hk hm he hr (above hk hp tp) hp tp (allowed (k := k) hx pos)
    d (y := x 1) tendsto_const_nhds
  exact .inl (tendsto_nhds_unique (tendsto_const_nhds (x := x)) l.1)

theorem below_rest (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hy : R ≤ Growth.Y k) (hx : x ∈ pool E R) (v : velocity k 0 E R x = 0) :
    x = corner E R := by
  have o : Orbit k 0 E R (fun _ => x) := by
    intro t _
    refine ⟨hx.1,hx.2,?_⟩
    rw [v]
    exact hasDerivAt_const _ _
  exact corner_only hk he hr hy (orbit_core o) x tendsto_const_nhds.mapClusterPt

theorem donor_pos (hk : ∀ i, 0 < k i) (he : 0 < E)
    (hx : x ∈ pool E R) (v : velocity k 0 E R x = 0) : 0 < x 3 := by
  by_contra! n
  have e := le_antisymm n (hx.1 3)
  have h (i) := congrFun v i
  have c : x 5 = 0 := by
    have a := h 5
    simp [velocity,envz_field,e] at a
    apply mul_left_cancel₀ (add_pos (hk 6) (hk 7)).ne'
    linarith only [a]
  have t : x 2 = 0 := by simpa [velocity,envz_field,e,c,(hk 4).ne'] using h 3
  have z : x 1 = 0 := by simpa [velocity,envz_field,t,(hk 2).ne'] using h 2
  have a : x 0 = 0 := by simpa [velocity,envz_field,c,z,t,(hk 0).ne'] using h 1
  have b : x 7 = 0 := by
    have w := h 7
    simp [velocity,envz_field,a] at w
    apply mul_left_cancel₀ (add_pos (hk 9) (hk 10)).ne'
    linarith only [w]
  have u : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
  linarith only [u,a,z,t,e,c,b,he]

end Eight
#print axioms Eight.at_rest
#print axioms Eight.below_rest
#print axioms Eight.donor_pos
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
