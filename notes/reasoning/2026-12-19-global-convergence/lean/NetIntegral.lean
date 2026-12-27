import NetCirculation
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Flat Sensor
variable {z : ℝ → Species}

def swept (k : Nine.Rates) (m : ℝ) (z : ℝ → Species) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, (speed k m (z u))^2

theorem swept_deriv (r : Run k m E R z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (swept k m z) ((speed k m (z t))^2) t := by
  let f := fun u => (speed k m (z u))^2
  have c : Continuous (fun x : Species => (speed k m x)^2) := by unfold speed net V; fun_prop
  have g (u : ℝ) (hu : 0 ≤ u) : ContinuousAt f u :=
    c.continuousAt.comp (r.d u hu).continuousAt
  have h : ContinuousOn f (Ici 0) := fun u hu => (g u hu).continuousWithinAt
  apply intervalIntegral.integral_hasDerivAt_right _ _ (g t ht.le)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact h.mono (fun _ hu => hu.1)
  exact (h.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht

theorem circulation (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ L > (0:ℝ), ∃ δ > (0:ℝ), ∀ z, Run k m E R z → ¬ Tendsto z atTop (𝓝 p) →
      ∀ᶠ a in atTop, ∀ n : ℕ,
        n*δ ≤ swept k m z (a+n*L)-swept k m z a := by
  obtain ⟨L,hl,δ,pd,b⟩ := blocks hk hm he hr hp
  refine ⟨L,hl,δ,pd,?_⟩
  intro z r bad
  obtain ⟨T,hT⟩ := eventually_atTop.mp (b z r bad)
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop 0] with a ha pa
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ≤ a+n*L := le_add_of_nonneg_right (by positivity)
    have step := hT _ (ha.trans h) (swept k m z)
      (fun t ht => swept_deriv r ((pa.trans_le h).trans_le ht.1))
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,← add_assoc]
    linarith only [ih,step]

#print axioms circulation
end
end GlobalEnvZ.Crossing.Net
