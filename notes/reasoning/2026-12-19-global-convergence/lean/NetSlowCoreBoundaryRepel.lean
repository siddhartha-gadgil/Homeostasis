import NetSlowCoreBoundaryAxis
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem moving_repel (hk : ∀ i, 0 < k i) (he : 0 < E) (v : Profile k E)
    {δ : ℝ} (pd : 0 < δ) :
    ∃ U ∈ 𝓝 (corner E (Growth.Y k)), ∀ᶠ l in 𝓝 k,
      ∀ x y : Species, x ∈ U → y ∈ U → ∀ d : Species, ‖d‖ = 1 → envzCons d = 0 →
        0 ≤ v.B δ d d → v.B δ d (secantField l x y d) < 0 := by
  let D := unit ∩ {d | 0 ≤ v.B δ d d}
  have c : Continuous (fun d => v.B δ d d) := by unfold Profile.B Critical.pair Critical.W; fun_prop
  have cp : IsCompact D := compact_unit.inter_right (isClosed_le continuous_const c)
  let f := fun q : (Nine.Rates × Species × Species) × Species =>
    v.B δ q.2 (secantField q.1.1 q.1.2.1 q.1.2.2 q.2)
  have cf : Continuous f := by
    unfold f Profile.B Critical.pair Critical.W
    norm_num [secantField]
    fun_prop
  let a := corner E (Growth.Y k)
  obtain ⟨r,pr,h⟩ := v.repel hk he pd
  have ev := Robust.uniform_near (x := (k,a,a)) cp f cf (by
    intro d hd
    exact h a a (by simpa [a] using pr) (by simpa [a] using pr) d (by simpa using hd.1.1) hd.1.2 hd.2)
  obtain ⟨V,hv,B,hb,sub⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨X,hx,Y,hy,sub'⟩ := mem_nhds_prod_iff.mp hb
  refine ⟨X ∩ Y,inter_mem hx hy,?_⟩
  filter_upwards [hv] with l hl x y sx sy d nd td bd
  exact sub (show (l,x,y) ∈ V ×ˢ B from ⟨hl,sub' ⟨sx.1,sy.2⟩⟩) d ⟨⟨by simpa using nd,td⟩,bd⟩

#print axioms moving_repel
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
