import NineSecant

/-! # Global asymptotic stability from a common convex body at positive growth -/

namespace GlobalEnvZ.Nine
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Set Topology
noncomputable section

variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : Species}

theorem Witness.decay_shift (hk : Witness k) {reverse : Bool} {u : ℝ}
    (safe : ∀ y, 0 ≤ y → Flow.Safe hk.ball
      (oriented reverse k x y - u • ContinuousLinearMap.id ℝ X : X →L[ℝ] X))
    (hx : Growth.PositiveSteady k m E R x) {y : ℝ → Species} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ y t) (ht : ∀ t ∈ Icc a b, envzCons (y t) = envzCons x) :
    Real.exp ((m-u)*b) * gauge hk.ball (pick (y b-x)) ≤ Real.exp ((m-u)*a) * gauge hk.ball (pick (y a-x)) := by
  let f := fun t => Real.exp ((m-u)*t) • pick (y t-x)
  have hf (t) (h : t ∈ Icc a b) : ∃ v : X → X, Flow.Safe hk.ball v ∧
      (∀ (c : ℝ) z, v (c • z) = c • v z) ∧ HasDerivAt f (v (f t)) t := by
    let v := oriented reverse k x (y t) - u • ContinuousLinearMap.id ℝ X
    have hv := safe (y t) (hn t h)
    have hh : ∀ (c : ℝ) z, v (c • z) = c • v z := fun c z => map_smul v c z
    have he := oriented_difference reverse k m E R (ht t h)
    refine ⟨v,hv,hh,?_⟩
    have hz : velocity k m E R x = 0 := funext hx.2
    rw [hz,sub_zero] at he
    have hp : HasDerivAt (fun s => pick (y s-x)) (pick (velocity k m E R (y t))) t := by
      exact pick_deriv (hd t h) x
    have hd' : HasDerivAt (fun s => Real.exp ((m-u)*s)) (Real.exp ((m-u)*t)*(m-u)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (m-u)).exp
    have he' : pick (velocity k m E R (y t)) =
        v (pick (y t-x)) - (m-u) • pick (y t-x) := by
      rw [he,sub_smul]
      simp only [v,_root_.sub_apply,_root_.smul_apply,
        ContinuousLinearMap.id_apply]
      abel
    have hprod := hd'.smul hp
    rw [he',smul_sub,mul_smul,sub_add_cancel,← map_smul] at hprod
    exact hprod
  have hc : ContinuousOn f (Icc a b) := by
    intro t h
    obtain ⟨_,_,_,hh⟩ := hf t h
    exact hh.continuousAt.continuousWithinAt
  have hs := Flow.nonincrease hk.body hab hc (by
    intro t h
    obtain ⟨v,hv,hh,hg⟩ := hf t (Ico_subset_Icc_self h)
    exact ⟨v,hv,hh,hg.hasDerivWithinAt⟩)
  simpa only [f,gauge_smul_of_nonneg (Real.exp_pos _).le,smul_eq_mul] using hs

theorem Witness.decay (hk : Witness k) (safe : hk.SafeAt x)
    (hx : Growth.PositiveSteady k m E R x) {y : ℝ → Species} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ y t) (ht : ∀ t ∈ Icc a b, envzCons (y t) = envzCons x) :
    Real.exp (m*b) * gauge hk.ball (pick (y b-x)) ≤ Real.exp (m*a) * gauge hk.ball (pick (y a-x)) := by
  have h := hk.decay_shift (reverse := false) (u := 0) (x := x) (by simpa [Witness.SafeAt,oriented,secant] using safe) hx hab hd hn ht
  simpa using h

theorem decay (hk : Certificate k) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) {y : ℝ → Species} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ y t) (ht : ∀ t ∈ Icc a b, envzCons (y t) = envzCons x) :
    Real.exp (m*b) * gauge hk.ball (pick (y b-x)) ≤ Real.exp (m*a) * gauge hk.ball (pick (y a-x)) :=
  hk.toWitness.decay (fun _ => secant_step hk hm hx) hx hab hd hn ht

theorem pick_eq (ht : envzCons x = 0) (hp : pick x = 0) : x = 0 := by
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp [envzCons] at h0 h1
  have hh := fun i => congrFun hp i
  simp [Fin.forall_fin_succ,vec,pick] at hh
  rcases hh with ⟨h,h',h'',h₃,h₄,h₅⟩
  ext i
  fin_cases i <;> simp <;> linarith

theorem attractor_shift (hk : Witness k) {reverse : Bool} {u : ℝ}
    (safe : ∀ y, 0 ≤ y → Flow.Safe hk.ball
      (oriented reverse k x y - u • ContinuousLinearMap.id ℝ X : X →L[ℝ] X)) (hm : u < m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R]) :
    Critical.Attractor k m E R x := by
  intro S hS _ z hz
  let d := fun w : Species => gauge hk.ball (pick (w-x))
  have hc : Continuous d := by
    apply (continuous_gauge hk.body.cv hk.body.neighborhood).comp (f := fun w : Species => pick (w-x))
    apply continuous_pi
    intro i
    fin_cases i <;> simp [vec,pick] <;> fun_prop
  obtain ⟨p,hp,hmax⟩ := hS.compact.exists_isMaxOn ⟨z,hz⟩ hc.continuousOn
  obtain ⟨y,h0,hy,hd⟩ := hS.lift p hp
  have h := hk.decay_shift safe hx (by norm_num : (-1:ℝ) ≤ 0) (fun t _ => hd t)
    (fun t _ => hS.nonneg _ (hy t)) (fun t _ => (hS.totals _ (hy t)).trans tx.symm)
  rw [h0,mul_zero,Real.exp_zero,one_mul] at h
  have he : Real.exp ((m-u)*(-1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle : d p ≤ Real.exp ((m-u)*(-1)) * d p :=
    h.trans (mul_le_mul_of_nonneg_left (hmax (hy (-1))) (Real.exp_pos _).le)
  have hz' : d z = 0 := by
    refine le_antisymm ((hmax hz).trans ?_) (gauge_nonneg _)
    by_contra! ht
    exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left ht he)
  apply sub_eq_zero.mp
  apply pick_eq
  · rw [map_sub,hS.totals _ hz,tx,sub_self]
  · exact (gauge_eq_zero hk.body.absorbs (hk.body.compact.isVonNBounded ℝ)).mp hz'

theorem attractor (hk : Witness k) (safe : hk.SafeAt x) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R]) :
    Critical.Attractor k m E R x := by
  exact attractor_shift hk (reverse := false) (x := x) (u := 0) (by simpa [Witness.SafeAt,oriented,secant] using safe) hm hx tx

#print axioms attractor

/-- Global asymptotic stability for arbitrary starting totals.
The attraction time is uniform on compact sets of initial states. -/
theorem nine_global (hk : Certificate k) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) :
    ∃ x : Species, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧
      (∀ y : ℝ → Species, 0 ≤ y 0 →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        Tendsto y atTop (𝓝 x)) ∧
      (∀ A : Set Species, IsCompact A → (∀ z ∈ A, 0 ≤ z) →
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → Species, y 0 ∈ A →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, T ≤ t → dist (y t) x < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → Species, 0 ≤ y 0 →
        dist (y 0) x < r → (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, 0 ≤ t → dist (y t) x < ε) := by
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk.pos hm he hr
  have tx := Critical.equilibrium_totals hm x hx.2
  have hat := attractor hk.toWitness (fun _ => secant_step hk hm.le hx) hm hx tx
  have hs : m = 0 → Growth.Y k < R := fun h => (hm.ne' h).elim
  have hu := Critical.uniform hk.pos hm.le he hr hs x hat
  have ha (z : Species) (hz : 0 ≤ z) : Sensor.admissible m E R z :=
    ⟨hz,fun h => (hm.ne' h).elim⟩
  refine ⟨x,hx,tx,?_,fun A hc hn => hu A hc (fun z h => ha z (hn z h)),?_⟩
  · intro y hy hd
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa using ha _ hy) ε hε
    exact ⟨T,hT y rfl hd⟩
  · intro ε hε
    obtain ⟨r,hp,h⟩ := Critical.stable hk.pos hm.le he hr hs x hat hx tx ε hε
    exact ⟨r,hp,fun y hy => h y hy (fun heq => (hm.ne' heq).elim)⟩

#print axioms decay
#print axioms nine_global
end
end GlobalEnvZ.Nine
