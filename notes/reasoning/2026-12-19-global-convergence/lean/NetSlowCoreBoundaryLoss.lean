import NetSlowCoreBoundaryDamping
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem moving_damping (hk : ∀ i, 0 < k i) (g : Gauge k E R)
    (a : Species) (n : ∀ i, 0 ≤ a i) (ha : a 6 ≤ R) (hb : E/2 ≤ a 3) (z : Critical.W k a = 0) :
    ∃ U ∈ 𝓝 a, ∀ᶠ l in 𝓝 k, ∀ x ∈ U, ∀ y ∈ U, ∀ d ∈ unit,
      g.L (touch d (secantField l x y d)) < 0 := by
  let f := fun q : (Nine.Rates × Species × Species) × Species =>
    g.L (mag (secantField q.1.1 q.1.2.1 q.1.2.2 q.2 - secantField k a a q.2)) -
      g.rate * Critical.W k (mag q.2)
  have cf : Continuous f := by
    have c : Continuous (fun q : (Nine.Rates × Species × Species) × Species =>
        secantField q.1.1 q.1.2.1 q.1.2.2 q.2 - secantField k a a q.2) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [secantField] <;> fun_prop
    have cm : Continuous mag := by unfold mag; fun_prop
    exact (g.L.continuous.comp (cm.comp c)).sub
      (continuous_const.mul ((Critical.continuous_W k).comp (cm.comp continuous_snd)))
  have ev := Robust.uniform_near (x := (k,a,a)) compact_unit f cf (by
    intro d hd
    have pos := mul_pos g.pos (mag_pos hk d hd.2 (away d hd))
    unfold f
    dsimp only
    rw [sub_self,show mag 0 = 0 by ext; simp [mag],map_zero,zero_sub]
    exact neg_neg_of_pos pos)
  obtain ⟨V,hv,B,hB,sub⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨X,hx,Y,hy,sub'⟩ := mem_nhds_prod_iff.mp hB
  refine ⟨X ∩ Y,inter_mem hx hy,?_⟩
  filter_upwards [hv] with l hl x sx y sy d hd
  have t := sub (show (l,x,y) ∈ V ×ˢ B from ⟨hl,sub' ⟨sx.1,sy.2⟩⟩) d hd
  have err : g.L (mag (secantField l x y d - secantField k a a d)) <
      g.rate * Critical.W k (mag d) := sub_neg.mp t
  have bound := (g.mono (fun i _ _ => touch_le d (secantField l x y d - secantField k a a d) i)).trans_lt err
  rw [← touch_diff,map_sub] at bound
  linarith only [bound,damping hk g a n ha hb z d hd.2]

#print axioms moving_damping
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
