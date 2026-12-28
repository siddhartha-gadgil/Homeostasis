import NetSlowCoreBoundaryDonorRates
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Donor
variable {X a : ℝ}

def along (k : Nine.Rates) (m E R : ℝ) (S : Set Species) (g j : Species → ℝ) :=
  ∀ (z : ℝ → Species), (∀ t, z t ∈ S) →
    (∀ t, HasDerivAt z (velocity k m E R (z t)) t) →
    ∀ t, HasDerivAt (fun i => g (z i)) (j (z t)) t

theorem top (h : invariant k m E R S) {g j : Species → ℝ}
    (c : Continuous g) (der : along k m E R S g j) :
    ∃ x ∈ S, (∀ y ∈ S, g y ≤ g x) ∧ j x = 0 := by
  obtain ⟨x,hx,mx⟩ := h.1.compact.exists_isMaxOn h.2 c.continuousOn
  obtain ⟨z,e,mem,dz⟩ := h.1.lift x hx
  have ma : IsLocalMax (fun i => g (z i)) 0 := by
    apply Eventually.of_forall
    intro i
    dsimp only
    rw [e]
    exact mx (mem i)
  exact ⟨x,hx,fun _ hy => mx hy,by simpa only [e] using ma.hasDerivAt_eq_zero (der z mem dz 0)⟩

def j (k : Nine.Rates) (m a : ℝ) (x : Species) :=
  k 10*k 7*(a-m/(k 10*k 7)*v k x-q k x)

theorem bounds (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (h : invariant k m E R S)
    (dq : along k m E R S (q k) (d k m X)) (dv : along k m E R S (v k) (j k m a)) :
    ∀ x ∈ S, 0 ≤ (k 7+m)*q k x-X ∧
      0 ≤ (k 7+m)*(a-m/(k 10*k 7)*v k x)-X := by
  have hq : along k m E R S (fun x => -q k x) (fun x => -d k m X x) :=
    fun z mem dz i => (dq z mem dz i).neg
  obtain ⟨i,hi,mi,di⟩ := top h (by unfold q; fun_prop) hq
  obtain ⟨w,hw,mw,dw⟩ := top h (by unfold v q; fun_prop) dv
  have hp := mul_pos (hk 10) (hk 7)
  have eq := (mul_eq_zero.mp dw).resolve_left hp.ne'
  have l : k 7*q k i = i 3+i 5 := mul_div_cancel₀ _ (hk 7).ne'
  unfold d at di
  have lo (x) (hx : x ∈ S) : 0 ≤ (k 7+m)*q k x-X := by
    have a₁ := neg_le_neg_iff.mp (mi x hx)
    linarith only [mul_le_mul_of_nonneg_left a₁ (add_nonneg (hk 7).le hm),
      l,di,h.1.nonneg i hi 3]
  intro x hx
  refine ⟨lo x hx,?_⟩
  have r : q k w ≤ a-m/(k 10*k 7)*v k x := by
    linarith only [eq,mul_le_mul_of_nonneg_left (mw x hx) (div_nonneg hm hp.le)]
  linarith only [lo w hw,mul_le_mul_of_nonneg_left r (add_nonneg (hk 7).le hm)]

end Donor
#print axioms Donor.bounds
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
