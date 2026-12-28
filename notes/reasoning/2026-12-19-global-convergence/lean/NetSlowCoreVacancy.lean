import NetSlowCoreBarrier
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

theorem vacancy_lower (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hu : u ∈ S)
    (exit : k 6+k 7+m ≤ G) (small : 2*(k 5*E) ≤ G) :
    (k 6+k 7+m)*E ≤ 2*vacancy k R G E u := by
  obtain ⟨w,hw,mn⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous (vacancy k R G E) by unfold vacancy available Cut.total; fun_prop).continuousOn
  have eq := vacancy_balance hs hw (Or.inl mn)
  apply le_trans _ (mul_le_mul_of_nonneg_left (show vacancy k R G E w ≤ vacancy k R G E u from mn hu)
    (by norm_num : (0:ℝ) ≤ 2))
  unfold vacancy
  let d := available k R w
  let l := k 6+k 7+m
  have ne := hs.nonneg w hw
  have mass : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (hs.totals w hw) 0
  have c : w 5 ≤ E := by linarith only [mass,ne 0,ne 1,ne 2,ne 3,ne 7]
  have f : w 3 ≤ E-w 5 := by linarith only [mass,ne 0,ne 1,ne 2,ne 7]
  have nd : k 5*w 4 ≤ d := by
    unfold d; rw [available_eq hs hw]; exact le_add_of_nonneg_right (mul_nonneg (hk 5).le (ne 5))
  have p := mul_nonneg (hk 5).le (ne 4)
  have pd := p.trans nd
  have pl : 0 < l := add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm
  have pg : 0 < G := pl.trans_le exit
  have a : l*E-(d+G)*(E-w 5) ≤ l*w 5-k 5*w 4*w 3 := by
    linarith only [mul_le_mul_of_nonneg_right exit (sub_nonneg.mpr c),
      mul_le_mul nd f (ne 3) pd]
  have po : pooled k m w ≤ l*E := by
    have nt : 0 ≤ Cut.total w := add_nonneg (ne 6) (ne 7)
    unfold pooled l
    linarith only [mul_nonneg (hk 10).le (ne 7),mul_nonneg hm nt,
      mul_le_mul_of_nonneg_left c (hk 7).le,
      mul_nonneg (add_nonneg (hk 6).le hm) ((ne 5).trans c)]
  have b : 2*k 5*pooled k m w*(E-w 5) ≤ (d+G)*(l*E) := by
    have pe := (ne 5).trans c
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left po (hk 5).le) (sub_nonneg.mpr c)
    linarith only [e,mul_le_mul_of_nonneg_right small (mul_nonneg pl.le pe),
      mul_nonneg pd (mul_nonneg pl.le pe),mul_nonneg (mul_nonneg (hk 5).le (mul_nonneg pl.le pe)) (ne 5)]
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos pd pg)
  change (-k 5*pooled k m w)*(E-w 5)+(d+G)*(l*w 5-k 5*w 4*w 3) = 0 at eq
  change (d+G)*(l*E) ≤ (d+G)*(2*((d+G)*(E-w 5)))
  linarith only [eq,b,mul_le_mul_of_nonneg_left a (add_nonneg pd pg.le)]

theorem upper_algebra {d b c z l v : ℝ} (pg : 0 < G) (pl : 0 < l) (pe : 0 < E)
    (nc : 0 ≤ c) (ce : c ≤ E) (pz : 0 ≤ Z) (gz : G*Z ≤ l*E)
    (fz : E-Z-c ≤ z) (bd : d-G/2 ≤ b) (nd : 0 ≤ d)
    (speed : v ≤ G*l) (eq : v*(E-Z-c)+(d-G)*(l*c-b*z) = 0) :
    (d-G)*(E-Z-c) ≤ 2*l*E := by
  rcases le_or_gt d G with h|h
  · have a := mul_le_mul_of_nonneg_left (sub_nonneg.mpr ce) (sub_nonneg.mpr h)
    linarith only [a,gz,mul_nonneg nd pz,mul_pos pl pe]
  rcases le_or_gt (E-Z-c) 0 with t|t
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) t).trans (by positivity)
  have a : d/2*(E-Z-c) ≤ b*z :=
    mul_le_mul (by linarith only [bd,h]) fz t.le (by linarith only [bd,h,pg])
  have u : v*(E-Z-c) ≤ G*l*E :=
    mul_le_mul speed (by linarith only [pz,nc]) t.le (by positivity)
  have pd := pg.trans h
  apply le_of_mul_le_mul_left _ pd
  linarith only [eq,u,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_left ce (mul_nonneg (sub_nonneg.mpr h.le) pl.le)]

#print axioms vacancy_lower
#print axioms upper_algebra
end
end GlobalEnvZ.Crossing.Net.SlowCore
