import ResidenceInventoryLower
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem inventory_prediction (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    {L d c p t z u H : ℝ} (ab : 35*E ≤ R) (hl : 0.24*R ≤ L)
    (trial : Trial k m E R L c p t z u H)
    (upper : R-0.30*R ≤ needC k m (0.30*R) ∨ E ≤ need k m R (0.30*R))
    (tight : E-need k m R L ≤ d*available k m E R L)
    (ha : d*Sensor.ratio k*E ≤ 1.2*(R/35))
    (hb : d*E ≤ 1.2*(R/35)*(k 9+k 10)*delay k) :
    (∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧
       L ≤ x 6+x 7 ∧ x 6+x 7 < 0.30*R) ∧ Cut.ClassGlobal k m E R := by
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk hm he (show 0 < R by linarith)
  have tx := Critical.equilibrium_totals hm x hx.2
  have low := trial_lower hk hm hx tx trial
  obtain ⟨hi,gas⟩ := inventory_global hk hm.le he hx tx ab hl low upper tight ha hb
  exact ⟨⟨x,hx,tx,low,hi⟩,gas⟩

#print axioms inventory_prediction
end
end GlobalEnvZ.Residence
