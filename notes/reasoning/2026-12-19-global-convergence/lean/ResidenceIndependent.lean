import ResidenceFraction
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

def independentTest (k : Fin 11 → ℝ) (Y M : ℝ) : Prop :=
  let K := k 9+k 10
  let H := k 8*Y
  let P := H*k 10/(k 0*K)
  let S := (K+H)/(k 0*K)
  P ≤ 1 ∧ P+M*S+max 0 ((k 10+M)/K-1) ≤ 2.1

theorem observed (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (M : ℝ) (hM : 0 < M) (hT : 1 ≤ M*delay k)
    (Y : ℝ) (sy : x 6 ≤ Y)
    (htest : let K := k 9+k 10
             let H := k 8*Y
             let P := H*k 10/(k 0*K)
             let S := (K+H)/(k 0*K)
             P ≤ 1 ∧ P+M*S+max 0 ((k 10+M)/K-1) ≤ 2.125) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have low := mul_le_mul_of_nonneg_right lo hr.le
  have high := mul_le_mul_of_nonneg_right hi hr.le
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hp : R ≤ x 4+x 6+x 7+E := by linarith

  let q := freeze k x hk hx.1
  let P := q.H*k 10/(q.A*q.K)
  let S := (q.K+q.H)/(q.A*q.K)
  have hH : q.H ≤ k 8*Y :=
    mul_le_mul_of_nonneg_left sy (hk 8).le
  have bp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH (hk 10).le)
    (mul_pos q.hA q.hK).le
  have bs := div_le_div_of_nonneg_right (add_le_add (le_refl q.K) hH)
    (mul_pos q.hA q.hK).le
  have p : P ≤ 1 := bp.trans htest.1
  have hn : Nonempty (Potential q (k 10)) := by
    by_cases ha : competition q ≤ 1
    · apply equilibrium_potential k m E R x hk hm hx tx
      linarith [mul_le_mul_of_nonneg_right ha hE.le]
    apply potential_exists
    have hl := (div_le_iff₀ (mul_pos q.hA q.hK)).mp (p.trans (le_of_not_ge ha))
    rw [← mul_div_assoc,div_le_iff₀ q.hK]
    linarith only [hl]
  obtain ⟨l⟩ := hn
  obtain ⟨eq,t,a⟩ := accounting l
  let w := l.rate*waiting q
  have hw : 0 ≤ w := mul_nonneg l.nonneg (div_pos (add_pos q.hJ q.hI)
    (mul_pos q.hJ q.hg)).le
  have hb : 0 ≤ 1 / competition q := (one_div_pos.mpr (div_pos (mul_pos q.hC q.hF)
    (mul_pos q.hB (add_pos q.hD q.hF)))).le
  have time : l.rate*cycle q + w ≤ 1 := by
    unfold w
    linarith only [t,mul_nonneg hb (l.bounds (hk 10).le).1]
  have hcy : 0 < cycle q := add_pos
    (div_pos (add_pos (add_pos q.hC q.hD) q.hF) (mul_pos q.hC q.hF))
    (one_div_pos.mpr q.hJ)
  have hw' : w ≤ 1 := by linarith only [time,mul_nonneg l.nonneg hcy.le]
  have hkq : q.K-k 9 = k 10 := by change k 9+k 10-k 9 = _; ring
  have hz : l.a+l.extra+1.125*w ≤ 2.125 := by
    apply interpolate q.hK (hk 9).le l.nonneg hw time hM hT a.le _ p
    · rw [hkq]
      exact le_trans (add_le_add (add_le_add bp (mul_le_mul_of_nonneg_left bs hM.le))
        le_rfl) htest.2
    rw [hkq]; rfl
  apply scaled_endpoints k m E R E 2.4 x hk hm hE hr hx tx le_rfl
    (ScaledShare.sucrose E R _ _ _ (hx.1 7).le hE hR (by linarith) (by linarith) hp) l
  dsimp only
  rw [mul_div_cancel_right₀ _ hE.ne']
  let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
  let v := l.rate * x 3 / x 4
  have hu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have hv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  apply fraction_bound hw hw' (by positivity) hv _ hz
  have b := (share_of_width k m E R x hk hm hx l (2-2*w)
    (by change 2-2*w+2*(1+l.p-l.rate/q.J) ≤ 2; rw [eq]; unfold w; linarith)
    (by linarith)).2
  rw [show (1:ℝ)/4*(2-(2-2*w)) = w/2 by ring] at b
  exact b

theorem independent (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (M : ℝ) (hM : 0 < M) (hT : 1 ≤ M*delay k)
    (htest : independentTest k (f*R) M) :
    Cut.ClassGlobal k m E R := by
  apply observed k m E R f x hk hm hE hx tx hR hf lo hi M hM hT (f*R) (by linarith [hx.1 7])
  exact ⟨htest.1,htest.2.trans (by norm_num : (2.1:ℝ) ≤ 2.125)⟩

#print axioms observed
#print axioms independent
end
end GlobalEnvZ.Residence
