import NetSlowCoreTurn
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem no_loop (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (sgn : Signs k m E R b g d β S) (emb : Topology.IsEmbedding (fun y : S => chart k b g d β y))
    (mem : ∀ t, x t ∈ S) (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    {a r : ℝ} (lt : a < r) (cl : x a = x r) (inj : InjOn x (Ico a r)) : False := by
  let z := imagePt k b g d β
  let γ := fun t => z (x t)
  have cg : ContDiff ℝ 1 γ := image_c1 dx
  have cz : Continuous z := by unfold z imagePt corrected lag Cut.total read; fun_prop
  have cv : Continuous (fun y => velocity k m E R y 5) :=
    (continuous_apply 5).comp (Sensor.smooth_velocity k m E R).continuous
  refine no_jordan (A := k 7/4) (B := -(k 7/2)) hs.compact cz
    (v_cont (k := k) (m := m) (E := E) (R := R) (b := b) (g := g) (d := d) (β := β)) cv
    ?_ ?_ (by linarith only [hk 7]) lt cg.contDiffOn.absolutelyContinuousOnInterval
    ?_ (congrArg z cl) ?_
  · intro y hy w hw eq l
    simp only [z,image_im,image_re] at eq l ⊢
    have p := (sgn w hw y hy).2.1 (sub_nonneg.mpr l)
    rw [eq,sub_self,abs_zero,mul_zero,add_zero] at p
    exact p
  · intro y hy w hw eq l
    simp only [z,image_im,image_re] at eq l ⊢
    have p := (sgn w hw y hy).2.2 (sub_nonneg.mpr l)
    rw [eq,sub_self,abs_zero,mul_zero,add_zero] at p
    exact p
  · intro t _
    refine ⟨x t,mem t,rfl,?_⟩
    have e := (image_deriv (b := b) (g := g) (d := d) (β := β) dx t).deriv
    unfold γ z
    rw [e]
    simp
  intro i hi j hj e
  apply inj hi hj
  have r := congrArg Complex.re e
  have s := congrArg Complex.im e
  simp only [γ,z,image_re,image_im] at r s
  exact congrArg Subtype.val (emb.injective (a₁ := ⟨x i,mem i⟩) (a₂ := ⟨x j,mem j⟩)
    (Prod.ext r s))

#print axioms no_loop
end
end GlobalEnvZ.Crossing.Net.SlowCore
