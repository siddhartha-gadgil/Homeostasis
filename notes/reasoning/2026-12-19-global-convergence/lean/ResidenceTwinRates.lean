import ResidenceTwin
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem twin_width {q : Chain} {O G H : ℝ} (l : Potential q O)
    (ho : 0 ≤ O) (ho' : O ≤ q.K) (hH : q.H ≤ H) (hg : 0 ≤ G)
    (h : let ν := ceiling q.C q.D q.F q.J
         (competition q ≤ G ∧ ν ≤ q.K-O+G*q.K) ∨
         (ν+H*((O+ν)/q.K))/q.A+max 0 ((O+ν)/q.K-1) ≤ G) :
    l.a + l.extra ≤ G := by
  let ν := ceiling q.C q.D q.F q.J
  obtain ⟨hν,hr,ha⟩ := branch_budget l ho
  have hK := q.hK
  rcases h with ⟨h₁,h₂⟩|h
  · have hx : ν * l.extra ≤ G * l.rate := by
      unfold Potential.extra
      rw [mul_max_of_nonneg _ _ hν.le,mul_zero]
      refine max_le (mul_nonneg hg l.nonneg) ?_
      rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hK]
      linarith only [mul_le_mul_of_nonneg_right h₂ l.nonneg,
        mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ho')]
    apply le_of_mul_le_mul_left _ hν
    unfold ν at hx
    linarith only [ha,hx,mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hr)]
  · apply le_trans _ h
    have hd := div_le_div_of_nonneg_right (add_le_add le_rfl hr : O + _ ≤ O + _) hK.le
    refine add_le_add ((le_div_iff₀ q.hA).mpr ?_) (max_le_max le_rfl (sub_le_sub hd le_rfl))
    rw [mul_comm,l.adp]
    exact add_le_add hr (mul_le_mul hH hd (div_nonneg (add_nonneg ho l.nonneg) hK.le)
      (q.hH.le.trans hH))

theorem twin_bound (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    {G : ℝ} (hg : 0 ≤ G) (h : l.a+l.extra ≤ G)
    (meas : 4*((2+G)*E) ≤ min (x 4) (x 6)) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨r,y⟩ := le_min_iff.mp meas
  apply twin_global hk hm he hx tx l ((1+G)*E)
    (by linarith only [mul_nonneg hg he.le]) (Or.inl (by
      linarith only [mul_le_mul_of_nonneg_right h he.le])) _ (by linarith) (by linarith)
  intro T hT _ z hz
  have up := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    z (hT.nonneg _ hz) (hT.totals _ hz)).2.1
  linarith only [up,mul_le_mul_of_nonneg_right h he.le]

def twinTest (k : Fin 11 → ℝ) (G Y : ℝ) : Prop :=
  let ν := ceiling (k 2) (k 3) (k 4) (k 7)
  let K := k 9+k 10
  (Sensor.ratio k ≤ G ∧ ν ≤ k 9+G*K) ∨
  (ν+k 8*Y*((k 10+ν)/K))/k 0+max 0 ((k 10+ν)/K-1) ≤ G

theorem twin_rates (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {G Y : ℝ} (hg : 0 ≤ G) (meas : 4*((2+G)*E) ≤ min (x 4) (x 6))
    (hY : x 6 ≤ Y) (test : twinTest k G Y) : Cut.ClassGlobal k m E R := by
  let q := freeze k x hk hx.1
  have hH : q.H ≤ k 8*Y := mul_le_mul_of_nonneg_left hY (hk 8).le
  have hn : Nonempty (Potential q (k 10)) := by
    by_cases ha : competition q ≤ G
    · apply equilibrium_potential k m E R x hk hm hx tx
      linarith only [mul_le_mul_of_nonneg_right ha he.le,he,mul_nonneg hg he.le,le_min_iff.mp meas |>.2]
    apply potential_exists
    rcases test with h|h
    · exact False.elim (ha h.1)
    let ν := ceiling q.C q.D q.F q.J
    have v : 0 < ν := by
      have c := q.hC
      have d := q.hD
      have f := q.hF
      have j := q.hJ
      unfold ν ceiling
      positivity
    have le : (ν+k 8*Y*((k 10+ν)/q.K))/q.A ≤ G :=
      (le_add_of_nonneg_right (le_max_left _ _)).trans h
    have b := (div_le_iff₀ q.hA).mp (le.trans (le_of_not_ge ha))
    have d := mul_le_mul hH (div_le_div_of_nonneg_right
      (show k 10 ≤ k 10+ν by linarith) q.hK.le)
      (div_nonneg (hk 10).le q.hK.le) (q.hH.le.trans hH)
    linarith only [b,d,v]
  obtain ⟨l⟩ := hn
  apply twin_bound hk hm he hx tx l hg _ meas
  apply twin_width l (hk 10).le (le_add_of_nonneg_left (hk 9).le) hH hg
  dsimp only
  rw [show q.K-k 10 = k 9 from add_sub_cancel_right _ _]
  exact test

#print axioms twin_width
#print axioms twin_bound
#print axioms twin_rates
end
end GlobalEnvZ.Residence
