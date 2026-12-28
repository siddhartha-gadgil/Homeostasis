import NetSlowCoreBoundaryPooled
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Sensor Critical

theorem pooled_ceiling (hk : ∀ i, 0 < k i) (u : Support k 0 E R S)
    (pos : ∀ x ∈ S, 0 < x 0) {y : ℝ} (flat : ∀ x ∈ S, Total.output x = y) :
    ∀ v ∈ S, v 6 ≤ Growth.Y k := by
  obtain ⟨x,hx,ma,d⟩ := u.peak (fun x => -x 7) (by fun_prop)
    (fun _ _ d => (hasDerivAt_pi.mp d 7).neg)
  have b := pooled_bound hk u flat x hx (fun v hv => neg_le_neg_iff.mp (ma v hv))
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  have hb : (k 9 + k 10) * β k = k 10 := mul_div_cancel₀ _ (add_pos h₉ h₁₀).ne'
  have hs : k 8 * β k * Growth.Y k = k 0 * ratio k := by
    unfold β Growth.Y envzACRValue ratio
    field_simp
  have e : x 6 ≤ Growth.Y k := by
    apply le_of_mul_le_mul_left _ (mul_pos (Critical.coeff hk).2.2.2 (pos x hx))
    simp [velocity,envz_field] at d
    linarith only [b,congrArg (fun a => β k*a) d,congrArg (fun a => x 7*a) hb,
      congrArg (fun a => x 0*a) hs]
  intro v hv
  have i := flat v hv
  have j := flat x hx
  unfold Total.output at i j
  linarith only [e,i,j,ma v hv]

theorem pooled_moves (hk : ∀ i, 0 < k i) (he : 0 < E)
    (hp : Growth.PositiveSteady k 0 E R p) (tp : envzCons p = ![E,R])
    (h : Critical.Core k 0 E R S) (ne : S.Nonempty)
    (hw : ∀ x ∈ S, 0 < Critical.W k x)
    (out : p ∉ S) (y : ℝ) : ∃ x ∈ S, Total.output x ≠ y := by
  by_contra! flat
  obtain ⟨x,hx,a⟩ := core_output hk he hp tp h ne hw out one_ne_zero
  rw [one_mul] at a
  exact (sub_pos.mp a).not_ge (pooled_ceiling hk (support_of_core h ne)
    (fun v hv => Critical.Core.adp hk he h v hv (hw v hv)) flat x hx)

#print axioms pooled_ceiling
#print axioms pooled_moves
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
