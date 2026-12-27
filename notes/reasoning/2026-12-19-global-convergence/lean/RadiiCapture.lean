import RadiiRelease
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}
theorem capture (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (c : 2*k 2 ≤ m) (o : 2*k 10 ≤ m) : Robust.good (k,m,E,R) := by
  have u := hk 2
  have v := hk 3
  have a : Frame k m (1/2) (1/2) 0 (1/2) := by
    refine ⟨hk,hm,by norm_num,by norm_num,le_rfl,zero_le_one,?_,?_,Or.inr le_rfl,
      by norm_num,by norm_num⟩
    · linarith only [c,(delivery_le hk hm).trans (min_le_left _ _)]
    · rw [sub_self,mul_zero]; positivity
  apply a.feedback he hr (by norm_num) (by linarith) (le_refl 1)
  · have := hk 9
    have := hk 10
    norm_num
    positivity
  have z : inlet k m (1/2) 0 ≤ 1/2 := by
    unfold inlet
    rw [div_le_iff₀ (by positivity)]
    linarith only [c]
  linarith only [mul_le_mul_of_nonneg_left z (hk 1).le,hm]

theorem free_release (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (pq : firstRate k m+secondRate k m ≤ m) (b : 2*k 1*firstRate k m ≤ m^2) :
    Robust.good (k,m,E,R) := by
  apply release hk hm he hr
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos (hk 8) he).le (sub_nonpos.mpr pq)).trans
      (mul_pos hm (add_pos (add_pos (hk 9) (hk 10)) hm)).le
  have e : 2*k 1*(firstRate k m/m) ≤ m := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    simpa [sq] using b
  linarith only [e,mul_le_mul_of_nonneg_left (frame hk hm).inlet_bound.2.1 (hk 1).le]

#print axioms capture
#print axioms free_release
end
end GlobalEnvZ.Width.Radii
