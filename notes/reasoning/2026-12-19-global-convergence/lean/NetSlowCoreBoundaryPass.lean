import NetSlowCoreBoundaryWitness
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem floor_cont {q : Robust.Params} (h : legal q) : ContinuousAt floorW q := by
  have c : ContinuousAt (fun w : Robust.Params => Growth.Y w.1) q :=
    (setpoint_cont h.1).comp (f := Prod.fst) (x := q) continuous_fst.continuousAt
  unfold floorW
  fun_prop

theorem stock_cont {q : Robust.Params} (h : legal q) (x : Species) :
    ContinuousAt (fun w : Robust.Params × Species => Critical.W w.1.1 w.2) (q,x) := by
  have c : Continuous (Function.uncurry stock) := by unfold Function.uncurry stock; fun_prop
  have u : ContinuousAt (fun w : Robust.Params × Species => weights w.1.1) (q,x) :=
    (weights_cont h.1).comp (f := fun w : Robust.Params × Species => w.1.1)
      (x := (q,x)) (by fun_prop)
  exact c.continuousAt.comp (f := fun w : Robust.Params × Species => (weights w.1.1,w.2))
    (x := (q,x)) (u.prodMk continuous_snd.continuousAt)

theorem pool_limit {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → Robust.Params} {z : ι → Species} {q : Robust.Params}
    (h : legal q) (out : q ∉ interior {b | safe b})
    (tu : Tendsto u l (𝓝 q)) (tz : Tendsto z l (𝓝 x))
    (mem : ∀ᶠ i in l, z i ∈ pool (u i).2.2.1 (u i).2.2.2)
    (low : ∀ᶠ i in l, floorW (u i) ≤ Critical.W (u i).1 (z i)) :
    x ∈ pool q.2.2.1 q.2.2.2 ∧ (q.2.1 = 0 → 0 < Critical.W q.1 x) := by
  have c : Continuous (fun a : Robust.Params => ![a.2.2.1,a.2.2.2]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨⟨isClosed_Ici.mem_of_tendsto tz (mem.mono fun i hi => hi.1),
    tendsto_nhds_unique_of_eventuallyEq
      ((envzCons.continuous_of_finiteDimensional.continuousAt (x := x)).tendsto.comp tz)
      ((c.continuousAt (x := q)).tendsto.comp tu) (mem.mono fun i hi => hi.2)⟩,?_⟩
  intro zero
  have hi := outside h out
  rw [width,zero,zero_div,lt_max_iff] at hi
  have gap : Growth.Y q.1 < q.2.2.2 := by
    simpa using (lt_div_iff₀ (Growth.Y_pos h.1)).mp
      (sub_pos.mp (hi.resolve_left (lt_irrefl _)))
  have f := (floor_cont h).tendsto.comp tu
  have w := (stock_cont h x).tendsto.comp (tu.prodMk_nhds tz)
  exact (lt_min (sub_pos.mpr gap) (add_pos h.2.2.1 h.2.2.2)).trans_le
    (le_of_tendsto_of_tendsto f w low)

#print axioms pool_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
