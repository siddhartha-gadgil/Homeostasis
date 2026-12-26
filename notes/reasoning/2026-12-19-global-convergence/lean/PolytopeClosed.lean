import PolytopeEquilibrium

/-! # Global stability above the closed-system threshold -/

namespace GlobalEnvZ.Ball
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section

variable {k : Fin 11 → ℝ} {E R : ℝ} {x : Species}

theorem closed_attractor (hk : Paired k) (he : 0 < E)
    (hx : Growth.PositiveSteady k 0 E R x) (tx : envzCons x = ![E,R]) :
    Critical.Attractor k 0 E R x := by
  intro S hS hw z hz
  let d := fun w : Species => gauge K (pick (w-x))
  have hc : Continuous d := by
    apply (continuous_gauge cv neighborhood).comp (f := fun w : Species => pick (w-x))
    apply continuous_pi
    intro i
    fin_cases i <;> simp [pick] <;> fun_prop
  obtain ⟨p,hp,hmax⟩ := hS.compact.exists_isMaxOn ⟨z,hz⟩ hc.continuousOn
  obtain ⟨y,h0,hy,hd⟩ := hS.lift p hp
  have ha := Critical.Core.adp hk.pos he hS p hp (hw rfl p hp)
  have hl : k 8*x 6 = 1 := by
    have h : x 6 = Growth.Y k := (closed_balances k E R x hk.pos hx).1
    rw [h,setpoint hk,mul_one_div,div_self (hk.pos 8).ne']
  let T := operator (k 1) (k 3) (k 10) (k 7) 1 (k 5*p 4) (k 5*x 3) (k 8*p 0) (k 6-k 3)
  have hg := mul_nonneg (hk.pos 5).le (hS.nonneg p hp 4)
  have hh := mul_pos (hk.pos 5) (hx.1 3)
  have hm := mul_pos (hk.pos 8) ha
  have hu := sub_nonneg.mpr hk.exit
  have hs : Safe T := frozen_safe hk.bmin hk.bmax hk.omin hk.omax hk.dmin hk.dmax
    (hk.pos 7).le hk.cat zero_le_one le_rfl hg hh.le hm.le hu
  have hi : Function.Injective T :=
    injective (hk.pos 1) (hk.pos 3) (hk.pos 10) (hk.pos 7) hg hh hm hu
  let f := fun t => pick (y t-x)
  have hf : HasDerivAt f (T (f 0)) 0 := by
    have hvel : velocity k 0 E R x = 0 := funext hx.2
    have h := secant 0 E R hk.a hk.c hk.f hk.n ((hS.totals p hp).trans tx.symm)
    rw [hl,hvel,sub_zero,zero_smul,sub_zero] at h
    change pick (velocity k 0 E R p) = T (pick (p-x)) at h
    change HasDerivAt f (T (pick (y 0-x))) 0
    rw [h0,← h]
    have hg' := hd 0
    rw [h0] at hg'
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [f,pick] <;> apply hasDerivAt_pi.mp hg'
  have hb : ∀ t, gauge K (f t) ≤ gauge K (f 0) := by
    intro t
    change d (y t) ≤ d (y 0)
    rw [h0]
    exact hmax (hy t)
  have hp' : d p = 0 := by
    rw [← h0]
    exact (congrArg (gauge K) (rigidity T hs hi f hf hb)).trans gauge_zero
  apply sub_eq_zero.mp
  apply pick_eq
  · rw [map_sub,hS.totals _ hz,tx,sub_self]
  · exact (gauge_eq_zero absorbs (compact.isVonNBounded ℝ)).mp
      (le_antisymm ((hmax hz).trans hp'.le) (gauge_nonneg _))

theorem closed_global (hk : Paired k) (he : 0 < E) (hr : 1/k 8 < R) :
    ∃ x : Species, Growth.PositiveSteady k 0 E R x ∧ envzCons x = ![E,R] ∧
      (∀ y : ℝ → Species, Sensor.admissible 0 E R (y 0) →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t) →
        Tendsto y atTop (𝓝 x)) ∧
      (∀ A : Set Species, IsCompact A → (∀ z ∈ A, Sensor.admissible 0 E R z) →
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → Species, y 0 ∈ A →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t) →
        ∀ t, T ≤ t → dist (y t) x < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → Species, 0 ≤ y 0 →
        envzCons (y 0) = ![E,R] → dist (y 0) x < r →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k 0 E R (y t)) t) →
        ∀ t, 0 ≤ t → dist (y t) x < ε) := by
  have hR := (one_div_pos.mpr (hk.pos 8)).trans hr
  rw [← setpoint hk] at hr
  obtain ⟨x,hx,tx⟩ := closed_exists hk he hr
  have hat := closed_attractor hk he hx tx
  have hu := Critical.uniform hk.pos le_rfl he hR (fun _ => hr) x hat
  refine ⟨x,hx,tx,?_,hu,?_⟩
  · intro y hy hd
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
    exact ⟨T,hT y rfl hd⟩
  · intro ε hε
    obtain ⟨r,hp,h⟩ := Critical.stable hk.pos le_rfl he hR (fun _ => hr) x hat hx tx ε hε
    exact ⟨r,hp,fun y hy ht => h y hy (fun _ => ht)⟩

#print axioms closed_global
end
end GlobalEnvZ.Ball
