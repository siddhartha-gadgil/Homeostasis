import NineEquilibrium

/-! # Global stability above the closed-system threshold -/

namespace GlobalEnvZ.Nine
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section

variable {k : Fin 11 → ℝ} {E R : ℝ} {x : Species}

theorem closed_oriented (hk : Witness k) {reverse : Bool}
    (safe : ∀ y, 0 ≤ y → Flow.Safe hk.ball (oriented reverse k x y)) (he : 0 < E)
    (hx : Growth.PositiveSteady k 0 E R x) (tx : envzCons x = ![E,R]) :
    Critical.Attractor k 0 E R x := by
  intro S hS hw z hz
  let d := fun w : Species => gauge hk.ball (pick (w-x))
  have hc : Continuous d := by
    apply (continuous_gauge hk.body.cv hk.body.neighborhood).comp (f := fun w : Species => pick (w-x))
    apply continuous_pi
    intro i
    fin_cases i <;> simp [pick,vec] <;> fun_prop
  obtain ⟨p,hp,hmax⟩ := hS.compact.exists_isMaxOn ⟨z,hz⟩ hc.continuousOn
  obtain ⟨y,h0,hy,hd⟩ := hS.lift p hp
  have ha := Critical.Core.adp hk.pos he hS p hp (hw rfl p hp)
  have hl : k 8*x 6 = Lmax k := by
    have h : x 6 = Growth.Y k := (closed_balances k E R x hk.pos hx).1
    rw [h,setpoint hk,mul_div_cancel₀ _ (hk.pos 8).ne']
  let T := oriented reverse k x p
  have hs : Flow.Safe hk.ball T := safe p (hS.nonneg p hp)
  have hi : Function.Injective T := by
    unfold T oriented
    rw [hl]
    have hn : 0 ≤ x := fun i => (hx.1 i).le
    apply injective hk _ _ (mul_pos (hk.pos 8) ha)
    · apply mul_nonneg (hk.pos 5).le
      split <;> first | exact hn 4 | exact hS.nonneg p hp 4
    · apply mul_nonneg (hk.pos 5).le
      split <;> first | exact hn 3 | exact hS.nonneg p hp 3
  let f := fun t => pick (y t-x)
  have hf : HasDerivAt f (T (f 0)) 0 := by
    have hvel : velocity k 0 E R x = 0 := funext hx.2
    have h := oriented_difference reverse k 0 E R ((hS.totals p hp).trans tx.symm)
    rw [hvel,sub_zero,zero_smul,sub_zero] at h
    change pick (velocity k 0 E R p) = T (pick (p-x)) at h
    change HasDerivAt f (T (pick (y 0-x))) 0
    rw [h0,← h]
    have hg' := hd 0
    rw [h0] at hg'
    exact pick_deriv hg' x
  have hb : ∀ t, gauge hk.ball (f t) ≤ gauge hk.ball (f 0) := by
    intro t
    change d (y t) ≤ d (y 0)
    rw [h0]
    exact hmax (hy t)
  have hp' : d p = 0 := by
    rw [← h0]
    exact (congrArg (gauge hk.ball) (Flow.rigidity hk.body T hs hi f hf hb)).trans gauge_zero
  apply sub_eq_zero.mp
  apply pick_eq
  · rw [map_sub,hS.totals _ hz,tx,sub_self]
  · exact (gauge_eq_zero hk.body.absorbs (hk.body.compact.isVonNBounded ℝ)).mp
      (le_antisymm ((hmax hz).trans hp'.le) (gauge_nonneg _))

theorem closed_attractor (hk : Witness k) (safe : hk.SafeAt x) (he : 0 < E)
    (hx : Growth.PositiveSteady k 0 E R x) (tx : envzCons x = ![E,R]) :
    Critical.Attractor k 0 E R x :=
  closed_oriented hk (reverse := false) safe he hx tx

theorem closed_global (hk : Certificate k) (he : 0 < E) (hr : Growth.Y k < R) :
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
  have hR := (threshold_pos hk.toWitness).trans hr
  obtain ⟨x,hx,tx⟩ := closed_exists hk.toWitness he hr
  have hat := closed_attractor hk.toWitness (fun _ => secant_step hk le_rfl hx) he hx tx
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

def ordered (hp : ∀ i, 0 < k i)
    (hb : 4*K k ≤ k 1) (hd : 5*K k/2 ≤ k 3) (hc : k 2 ≤ K k/2)
    (hf : k 4 ≤ 4*k 10) (ha : k 0 ≤ k 1) (hu : max (k 4) (k 10) ≤ k 6)
    (hj : k 7 ≤ min (k 0) (min (k 10) (K k/2))) : Config k := by
  have ho : k 10 < K k := by unfold K; linarith [hp 9]
  have h : Order (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (k 7) (K k) (k 10) :=
    ⟨hp 0,hp 2,hp 4,hp 7,ho,hb,hd,hc,hf,ha,(max_le_iff.mp hu).1,(max_le_iff.mp hu).2,
      (le_min_iff.mp hj).1,(le_min_iff.mp (le_min_iff.mp hj).2).1,
      (le_min_iff.mp (le_min_iff.mp hj).2).2⟩
  exact ⟨hp,_,_,_,h.test⟩

#print axioms ordered
#print axioms closed_global
end
end GlobalEnvZ.Nine
