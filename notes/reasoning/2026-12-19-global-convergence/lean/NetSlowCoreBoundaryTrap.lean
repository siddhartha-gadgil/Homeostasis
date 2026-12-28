import NetSlowCoreBoundaryLive
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical
def frame (q : Robust.Params) : Frame := (q.1,q.2.1,q.2.2.1,q.2.2.2,0)
theorem frame_cont : Continuous frame := by unfold frame; fun_prop

theorem corner_trap (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : R ≤ Growth.Y k)
    {U : Set Species} (hu : U ∈ 𝓝 (corner E R)) :
    ∀ᶠ q in 𝓝 ((k,0,E,R) : Robust.Params), ∀ S, Robust.core q S → S ⊆ U := by
  obtain ⟨V,vu,vo,cv⟩ := mem_nhds_iff.mp hu
  let a := ((k,0,E,R) : Robust.Params)
  obtain ⟨B,hb,nn,bnd⟩ := Robust.nearby_box a
  let K := (Metric.closedBall (frame a) 1 ×ˢ B) ∩
    {w : Point | envzCons w.2 = ![w.1.2.2.1,w.1.2.2.2.1]}
  have hc : IsCompact K := by
    apply ((isCompact_closedBall _ _).prod hb).inter_right
    apply isClosed_eq (envzCons.continuous_of_finiteDimensional.comp continuous_snd)
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have core := live_core (k := k) (m := 0) (E := E) (R := R) (p := 0) hc
    (fun x hx => ⟨nn _ hx.1.2,hx.2⟩)
  let C := Prod.fst '' (live K ∩ Prod.snd ⁻¹' Vᶜ)
  have cl : IsClosed C := ((live_compact hc).inter_right
    (vo.isClosed_compl.preimage continuous_snd)).image continuous_fst |>.isClosed
  have out : frame a ∉ C := by
    rintro ⟨⟨q,x⟩,⟨h,bad⟩,eq⟩
    change q = frame a at eq
    subst q
    apply bad
    exact (corner_only hk he hr hy core x h).symm ▸ cv
  have near : ∀ᶠ q in 𝓝 a, frame q ∈ Metric.closedBall (frame a) 1 ∩ Cᶜ :=
    frame_cont.continuousAt.eventually (inter_mem (Metric.closedBall_mem_nhds _ one_pos)
      (cl.isOpen_compl.mem_nhds out))
  filter_upwards [near,bnd] with q hq b S h x hx
  apply vu
  by_contra bad
  apply hq.2
  have inc (y) (hy' : y ∈ S) : (frame q,y) ∈ K :=
    ⟨⟨hq.1,b S h hy'⟩,h.totals y hy'⟩
  exact ⟨(frame q,x),⟨into_live h inc x hx,bad⟩,rfl⟩

#print axioms corner_trap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
