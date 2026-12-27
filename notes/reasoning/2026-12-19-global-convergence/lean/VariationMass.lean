import VariationPair
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

open Sensor
abbrev move (t : ℝ) (x : Species) := (q.flow t (m,x)).2

theorem move_diff (t : ℝ) (x : Species) :
    DifferentiableAt ℝ (q.move t) x := by
  have a := ((q.regular.differentiable (by norm_num) (t,m,x)).comp x
    ((hasFDerivAt_const t x).prodMk ((hasFDerivAt_const m x).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) x))).differentiableAt).snd
  exact a

theorem move_deriv (t : ℝ) (x v : Species) :
    fderiv ℝ (q.move t) x v = (q.tangent (m,x) (0,v) t).2 := by
  have d : DifferentiableAt ℝ (q.flow t) (m,x) :=
    (q.regular.differentiable (by norm_num) (t,m,x)).comp (m,x)
      ((hasFDerivAt_const t (m,x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (m,x))).differentiableAt
  have a := d.hasFDerivAt.comp x ((hasFDerivAt_const m x).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) x))
  exact DFunLike.congr_fun ((q.move_diff t x).hasFDerivAt.unique a.snd) v

theorem move_add (t s : ℝ) (x : Species) :
    q.move (t+s) x = q.move t (q.move s x) := by
  have a : q.flow s (m,x) = (m,q.move s x) := Prod.ext (q.growth _ _) rfl
  unfold move
  rw [q.flow.map_add,a]

theorem move_onto (t : ℝ) (x : Species) :
    Function.Surjective (fderiv ℝ (q.move t) x) := by
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ (q.move t) x).toLinearMap)).mp
  have e : q.move (-t) ∘ q.move t = id := by
    funext y
    rw [Function.comp_apply,← q.move_add,neg_add_cancel]
    simp [move]
  have a := (q.move_diff (-t) (q.move t x)).hasFDerivAt.comp x (q.move_diff t x).hasFDerivAt
  rw [e] at a
  have b := a.unique (hasFDerivAt_id x)
  exact Function.LeftInverse.injective (g := fderiv ℝ (q.move (-t)) (q.move t x))
    (fun v => DFunLike.congr_fun b v)

theorem move_totals_at (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    {x : Species} (hx : (m,x) ∈ initial k m E R) (v : Species) {t : ℝ} (ht : 0 ≤ t) :
    envzCons (fderiv ℝ (q.move t) x v) = Real.exp (-(m*t)) • envzCons v := by
  let C := envzCons.toContinuousLinearMap
  have eq : C ∘ q.move t =ᶠ[𝓝 x] fun y => ![E,R] + Real.exp (-(m*t)) • (C y - ![E,R]) := by
    have near : ∀ᶠ y in 𝓝 x, (m,y) ∈ initial k m E R :=
      (show ContinuousAt (fun y : Species => (m,y)) x by fun_prop).eventually
        ((open_initial k m E R).mem_nhds hx)
    filter_upwards [near] with y hy
    obtain ⟨u,hu,du,nu,_⟩ := initial_value k m E R hk hy.1.le he hr y (fun i => (hy.2.2.1 i).le)
    have e := q.forward (show (m,u 0) ∈ initial k m E R by rwa [hu]) nu du t ht
    rw [hu] at e
    change envzCons (q.flow t (m,y)).2 = ![E,R] + Real.exp (-(m*t)) • (envzCons y - ![E,R])
    rw [e]
    ext i
    simp only [finite_totals k m E R u t ht (fun t ht => du t ht.1),hu,
      Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have a := C.hasFDerivAt.comp x (q.move_diff t x).hasFDerivAt
  have b := ((C.hasFDerivAt (x := x)).sub_const ![E,R]).const_smul (Real.exp (-(m*t)))
  have d := a.unique ((b.const_add ![E,R]).congr_of_eventuallyEq eq)
  exact DFunLike.congr_fun d v

theorem move_totals (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    {x : Species} (hx : (m,x) ∈ initial k m E R) (v : Species) :
    envzCons (fderiv ℝ (q.move 1) x v) = Real.exp (-m) • envzCons v := by
  simpa using q.move_totals_at hk he hr hx v (t := 1) zero_le_one

#print axioms move_totals

end Model
end
end GlobalEnvZ.Variation
