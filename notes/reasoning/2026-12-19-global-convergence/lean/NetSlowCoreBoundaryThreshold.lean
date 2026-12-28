import NetSlowCoreBoundaryTrap
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical

set_option maxHeartbeats 500000 in
theorem near_threshold (hk : ∀ i, 0 < k i) (he : 0 < E) :
    ∀ᶠ q in 𝓝 ((k,0,E,Growth.Y k) : Robust.Params),
    (∀ i, 0 < q.1 i) → 0 ≤ q.2.1 → 0 < q.2.2.1 →
    ∀ S, Robust.core q S → (q.2.1 = 0 → ∀ x ∈ S, 0 < Critical.W q.1 x) →
      S.Subsingleton := by
  let a := ((k,0,E,Growth.Y k) : Robust.Params)
  let b := corner E (Growth.Y k)
  have hr := Growth.Y_pos hk
  have f : ContinuousAt (fun w : Robust.Params × Species => stock (weights w.1.1) w.2)
      (a,b) := by
    have c : Continuous (Function.uncurry stock) := by unfold Function.uncurry stock; fun_prop
    have u : ContinuousAt (fun w : Robust.Params × Species => weights w.1.1) (a,b) :=
      (weights_cont hk).comp (f := fun w : Robust.Params × Species => w.1.1)
        (x := (a,b)) (by fun_prop)
    exact c.continuousAt.comp (f := fun w : Robust.Params × Species => (weights w.1.1,w.2))
      (x := (a,b)) (u.prodMk continuous_snd.continuousAt)
  have small : ∀ᶠ w : Robust.Params × Species in 𝓝 (a,b),
      stock (weights w.1.1) w.2 < w.1.2.2.1 + w.1.2.2.2 := by
    apply Filter.Tendsto.eventually_lt f (show ContinuousAt
      (fun w : Robust.Params × Species => w.1.2.2.1+w.1.2.2.2) (a,b) by fun_prop)
    simpa [a,b,stock,corner] using add_pos he hr
  obtain ⟨V,hv,B,hb,sub⟩ := mem_nhds_prod_iff.mp small
  obtain ⟨U,hu,ev⟩ := moving_alignment hk he
  have near := (continuous_fst.continuousAt (x := a)).eventually ev
  have trap := corner_trap hk he hr le_rfl (inter_mem hu hb)
  filter_upwards [hv,near,trap] with q hq al tr hqk hm hE S h w
  exact ordered_core hqk hE hm h w
    (fun x hx => sub (show (q,x) ∈ V ×ˢ B from ⟨hq,(tr S h hx).2⟩))
    (al _ _ _ hm S h (fun _ hx => (tr S h hx).1))

#print axioms near_threshold
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
