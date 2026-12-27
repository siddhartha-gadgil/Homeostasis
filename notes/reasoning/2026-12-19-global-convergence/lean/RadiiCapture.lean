import RadiiRelease
import RadiiBranches
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}
theorem capture_at (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (c : 2*k 2 ≤ m) (hp : Growth.PositiveSteady k m E R p)
    (guard : Safe k m (1/2) (k 8*p 6)) : Robust.good (k,m,E,R) := by
  have u := hk 2
  have v := hk 3
  have a : Frame k m (1/2) (1/2) 0 (1/2) := by
    refine ⟨hk,hm,by norm_num,by norm_num,le_rfl,zero_le_one,?_,?_,Or.inr le_rfl,
      by norm_num,by norm_num⟩
    · linarith only [c,(delivery_le hk hm).trans (min_le_left _ _)]
    · rw [sub_self,mul_zero]; positivity
  apply a.feedback_at he hr (by norm_num) hp guard (le_refl 1)
  · have := hk 9
    have := hk 10
    norm_num
    positivity
  have z : inlet k m (1/2) 0 ≤ 1/2 := by
    unfold inlet
    rw [div_le_iff₀ (by positivity)]
    linarith only [c]
  linarith only [mul_le_mul_of_nonneg_left z (hk 1).le,hm]

theorem capture (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (c : 2*k 2 ≤ m) (o : 2*k 10 ≤ m) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  exact capture_at hk hm he hr c hp (safe_full hk hm (by linarith) _)

theorem capture_association (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (c : 2*k 2 ≤ m) (bind : 2*k 8*(serial k m*E) ≤ m^2) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  apply capture_at hk hm he hr c hp
  rcases le_total (k 10) (m*(1/2)) with lo|hi
  · exact safe_full hk hm lo _
  have fy : m*p 6 < serial k m*E := by
    linarith only [serial_flux hk hm hp,mul_pos (hk 10) (hp.1 7),mul_pos hm (hp.1 7)]
  have ky : k 8*p 6 < m*(1/2) := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [bind,mul_lt_mul_of_pos_left fy (hk 8)]
  apply safe_of_load hk hm hp hi
  have eq : velocity k m E R p 7 = 0 := hp.2 7
  norm_num [velocity,envz_field] at eq
  linarith only [eq,mul_lt_mul_of_pos_right ky (hp.1 0),mul_pos (hk 9) (hp.1 7),mul_pos hm (hp.1 7)]

#print axioms capture_at
#print axioms capture_association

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
