import RegulatorTotals

namespace GlobalEnvZ.Regulator
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open Chemical (residence V cutoff)
noncomputable section

variable {k : Nine.Rates} {x : Species} {m E R M : ℝ}

def factor (k : Nine.Rates) (M g : ℝ) :=
  1+residence k M*(M+g)+(1+k 7/k 10)*g/k 7

theorem accounting (hp : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R]) :
    k 5*E ≤ k 5*x 3 * factor k m (k 5*x 4) := by
  have e3 := hx.2 3
  have e5 := hx.2 5
  have e6 := hx.2 6
  have e7 := hx.2 7
  have t0 := congrFun tx 0
  norm_num [envz_field,envzCons] at e3 e5 e6 e7 t0
  have ht := Chemical.nucleotide hp hm hx
  have hb := hp 5
  have hj := hp 7
  have ho := hp 10
  have ft : k 4*x 2 ≤ (m+k 5*x 4)*x 3 := by linarith only [e3,mul_pos (hp 6) (hx.1 5)]
  have ch : x 5+x 7 ≤ (1+k 7/k 10)*x 5 := by
    have h : x 7 ≤ k 7/k 10*x 5 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ho]
      linarith only [e6,e7,mul_nonneg hm (hx.1 6).le,mul_nonneg hm (hx.1 7).le]
    linarith only [h]
  have cx : x 5 ≤ k 5*x 4*x 3/k 7 := by
    rw [le_div_iff₀ hj]
    linarith only [e5,mul_pos (hp 6) (hx.1 5),mul_nonneg hm (hx.1 5).le]
  have ch' := ch.trans (mul_le_mul_of_nonneg_left cx (by positivity))
  have tot : E ≤ x 3 * factor k m (k 5*x 4) := by
    unfold factor
    simp only [div_eq_mul_inv] at ch' ⊢
    linarith only [t0,ht,ch',mul_le_mul_of_nonneg_left ft (Chemical.residence_pos hp hm).le]
  exact (mul_le_mul_of_nonneg_left tot hb.le).trans_eq (mul_assoc _ _ _).symm

theorem factor_mono (hp : ∀ i, 0 < k i) (hm : 0 ≤ m) (hu : m ≤ M)
    {g g' : ℝ} (hg : 0 ≤ g) (h : g ≤ g') : factor k m g ≤ factor k M g' := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h4 := hp 4
  have h7 := hp 7
  have h10 := hp 10
  have ht : residence k m ≤ residence k M := by
    unfold Chemical.residence
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (by positivity)) (by positivity))
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul ht (add_le_add hu h) (add_nonneg hm hg) (Chemical.residence_pos hp (hm.trans hu)).le))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) h7.le)

theorem combined (h : Order k) (he : 0 < E) (hr : 0 < R)
    (hc : cutoff k ≤ M)
    (hb : max (V k-k 6) 0 * factor k M (G k) ≤ k 5*E)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Chemical.Stable k m E R x := by
  rcases le_or_gt m M with hu|hu
  · obtain ⟨x,hx,tx⟩ := exists_steady h hm he hr hy
    refine ⟨x,hx,tx,?_⟩
    rcases le_or_gt (G k) (k 5*x 4) with hg|hg
    · exact rate_order h hm he hr hx tx hg
    apply Chemical.rate_order h.toOrder hm he hr hx tx
    have hv := mul_pos (h.pos 5) (hx.1 3)
    have hp := mul_pos (h.pos 5) (hx.1 4)
    have ht := factor_mono h.pos hm hu hp.le hg.le
    have hle := hb.trans ((accounting h.pos hm hx tx).trans (mul_le_mul_of_nonneg_left ht hv.le))
    have hf : 0 < factor k M (G k) := by
      have := hp.trans hg
      have := Chemical.residence_pos h.pos (hm.trans hu)
      have := h.pos 7
      have := h.pos 10
      have := hm.trans hu
      unfold factor
      positivity
    linarith only [(le_max_left _ _).trans (le_of_mul_le_mul_right hle hf)]
  · have hp : 0 ≤ cutoff k :=
      mul_nonneg (le_max_right _ _) (zero_le_one.trans (Chemical.amp_ge h.pos))
    exact Chemical.beyond_cutoff h.toOrder he hr ((hp.trans hc).trans_lt hu) (hc.trans hu.le)

/-- No restriction on R or the output association coefficient, apart from
the closed-system threshold for the positive branch. -/
theorem sample_combined {I b a : ℝ} (hi : 0 < I) (hb : 0 < b) (ha : 0 < a)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (hs : 1741/100 ≤ b*E)
    (hy : m = 0 → 1/(15*a) < R) :
    let k : Nine.Rates := ![2,10,1,5,1,b,I,1/2,a,1,1]
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Chemical.Stable k m E R x := by
  let k : Nine.Rates := ![2,10,1,5,1,b,I,1/2,a,1,1]
  have ord : Order k := by
    constructor
    · constructor
      · intro i
        fin_cases i <;> norm_num [k] <;> assumption
      all_goals norm_num [k,Lmax,K,cap]
    · norm_num [k]
  have hv : V k = 1/4 := by norm_num [k,V,Chemical.floorRate,K,max_def]
  have hmax : max (V k-k 6) 0 ≤ 1/4 :=
    max_le (by linarith [ord.pos 6]) (by norm_num)
  have hc : cutoff k ≤ 3/10 := by
    unfold cutoff
    rw [show Chemical.amplification k = 6/5 by norm_num [Chemical.amplification,k]]
    linarith
  have hf : factor k (3/10) (G k) = 1741/25 := by
    norm_num [k,factor,residence,G,threshold,delta,max_def]
  apply combined ord he hr hc _ hm
  · intro hz
    rw [show Growth.Y k = 1/(15*a) by
      norm_num [Growth.Y,envzACRValue,k]; field_simp; ring]
    exact hy hz
  · rw [hf,show k 5 = b by rfl]
    linarith

#print axioms combined
#print axioms sample_combined
end
end GlobalEnvZ.Regulator
