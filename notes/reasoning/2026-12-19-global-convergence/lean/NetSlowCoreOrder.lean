import NetSlowCoreVacancy
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

theorem vacancy_upper (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hu : u ∈ S) (pg : 0 < G) (pz : 0 ≤ Z)
    (mob : ∀ y ∈ S, mobile y ≤ Z) (gz : G*Z ≤ (k 6+k 7+m)*E)
    (small : 2*(k 5*E) ≤ G) (loss : 2*k 5*k 10*Z ≤ G*(k 6+k 7+m)) :
    vacancy k R (-G) (E-Z) u ≤ 2*(k 6+k 7+m)*E := by
  obtain ⟨w,hw,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (vacancy k R (-G) (E-Z)) by unfold vacancy available Cut.total; fun_prop).continuousOn
  have eq := vacancy_balance hs hw (Or.inr mx)
  apply le_trans (show vacancy k R (-G) (E-Z) u ≤ vacancy k R (-G) (E-Z) w from mx hu)
  have n := hs.nonneg w hw
  have mass : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (hs.totals w hw) 0
  have c : w 5 ≤ E := by linarith only [mass,n 0,n 1,n 2,n 3,n 7]
  have z := mob w hw
  unfold mobile at z
  have pl := add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm
  refine upper_algebra pg pl he (n 5) c pz gz ?_ ?_ ?_ ?_ eq
  · linarith only [mass,z]
  · rw [available_eq hs hw]
    linarith only [small,mul_le_mul_of_nonneg_left c (hk 5).le]
  · rw [available_eq hs hw]
    exact add_nonneg (mul_nonneg (hk 5).le (n 4)) (mul_nonneg (hk 5).le (n 5))
  have h : w 7 ≤ Z := by linarith only [n 0,n 1,n 2,z]
  unfold pooled
  linarith only [loss,mul_le_mul_of_nonneg_left h (mul_pos (hk 5) (hk 10)).le,
    mul_le_mul_of_nonneg_left (output_cap hk hm hs hw) (hk 5).le,
    mul_le_mul_of_nonneg_right small (hk 7).le,mul_nonneg pg.le (add_nonneg (hk 6).le hm),
    mul_nonneg (mul_pos (hk 5) (hk 7)).le (n 5)]

theorem occupancy_order (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S) (pg : 0 < G) (pz : 0 ≤ Z)
    (mob : ∀ y ∈ S, mobile y ≤ Z) (gz : G*Z ≤ (k 6+k 7+m)*E)
    (exit : k 6+k 7+m ≤ G/16) (small : 2*(k 5*E) ≤ G/16)
    (loss : 2*k 5*k 10*Z ≤ G*(k 6+k 7+m))
    (lo : available k R u ≤ G/16) (hi : 2*G ≤ available k R v) :
    u 5 < v 5 := by
  let l := k 6+k 7+m
  have pl : 0 < l := add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm
  have a := vacancy_lower hk hm hs hu exit small
  have b := vacancy_upper hk hm he hs hv pg pz mob gz (by linarith) loss
  unfold vacancy at a b
  have n := hs.nonneg u hu
  have mass : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have c : u 5 ≤ E := by linarith only [mass,n 0,n 1,n 2,n 3,n 7]
  have low : 4*(l*E) ≤ G*(E-u 5) := by
    unfold l
    linarith only [a,mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr c)]
  by_contra! bad
  have pos : 0 ≤ E-Z-v 5 := by
    apply nonneg_of_mul_nonneg_right _ pg
    change G*Z ≤ l*E at gz
    linarith only [low,gz,mul_pos pl he,mul_le_mul_of_nonneg_left bad pg.le]
  change G*Z ≤ l*E at gz
  change (available k R v+-G)*(E-Z-v 5) ≤ 2*l*E at b
  linarith only [low,gz,mul_pos pl he,mul_le_mul_of_nonneg_left bad pg.le,b,
    mul_le_mul_of_nonneg_right hi pos]

#print axioms vacancy_upper
#print axioms occupancy_order
end
end GlobalEnvZ.Crossing.Net.SlowCore
