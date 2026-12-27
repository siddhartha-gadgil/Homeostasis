import NetChain
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


theorem binding (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R p)
    (nn : 0 ≤ x) {d : ℝ} (da : s*velocity k m E R x 7 = 0)
    (hi : s*(x 7-p 7) = d*p 7) (hv : s*(V x-V p) ≤ d*p 7) :
    0 ≤ X (s • (x-p)-d • p) := by
  have e : velocity k m E R p 7 = 0 := hp.2 7
  have y : s*(x 6-p 6) ≤ 0 := by unfold V at hv; linarith only [hi,hv]
  have bc := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 8).le (nn 0)) y
  apply le_of_mul_le_mul_left _ (mul_pos (hk 8) (hp.1 6))
  simp only [X,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simp [velocity,envz_field,-mul_eq_zero] at e da
  linarith only [da,bc,congrArg (fun a => (s+d)*a) e,
    congrArg (fun a => (k 8*p 6+k 9+k 10+m)*a) hi]

theorem dominates (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (h : Support k m E R S)
    (hs : s ≠ 0) (out : p ∉ S) :
    ∃ x ∈ S, 0 < s*(net k x-net k p) ∧
      ∀ y ∈ S, m*(s*(y 7-p 7)) < s*(net k x-net k p) := by
  have test : Test (fun x => x 7) := ⟨continuous_apply _,fun _ _ d => hasDerivAt_pi.mp d _⟩
  obtain ⟨a,ha,ma,da⟩ := peak h test s p
  change s*velocity k m E R a 7 = 0 at da
  have hh (y : Species) (hy : y ∈ S) : s*(y 7-p 7) ≤ s*(a 7-p 7) := ma y hy
  obtain ⟨b,hb,bp⟩ := joint hk hm he hp h hs out
  have ap : 0 < s*(a 7-p 7) := (lt_min_iff.mp bp).1.trans_le (hh b hb)
  suffices ∃ x ∈ S, m*(s*(a 7-p 7)) < s*(net k x-net k p) by
    obtain ⟨x,hx,lt⟩ := this
    exact ⟨x,hx,(mul_pos hm ap).trans lt,fun y hy =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hh y hy) hm.le) lt⟩
  by_contra! bad
  let d := s*(a 7-p 7)/p 7
  have hd : 0 < d := div_pos ap (hp.1 7)
  have eq : s*(a 7-p 7) = d*p 7 := (div_mul_cancel₀ _ (hp.1 7).ne').symm
  have ep := pooled k m E R p
  rw [show velocity k m E R p = 0 from funext hp.2] at ep
  have pv : V 0 = 0 := by simp [V]
  rw [pv] at ep
  have hc (y : Species) (hy : y ∈ S) : k 7*(s*(y 5-p 5)-d*p 5) ≤ 0 := by
    have l := bad y hy
    unfold net at ep l
    unfold V at ep
    linarith only [l,congrArg (fun t => d*t) ep,mul_pos (mul_pos hd hm) (hp.1 6),
      mul_le_mul_of_nonneg_left (hh y hy) (hk 10).le,
      congrArg (fun t => (m+k 10)*t) eq]
  have lt := comparison hk hm he hp h hd (fun y hy => (hh y hy).trans_eq eq) hc a ha
  apply lt.not_ge
  apply binding hk hp (h.nn a ha) da eq
  obtain ⟨u,hu,mu,du⟩ := peak h vtest s p
  have sc (y : Species) : V (s • y) = s*V y := by
    simp only [V,Pi.smul_apply,smul_eq_mul]; ring
  rw [sc,pooled] at du
  have au : s*(V a-V p) ≤ s*(V u-V p) := by
    have e := mu a ha
    simp only [V,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at e ⊢
    linarith only [e]
  rw [← eq]
  apply le_of_mul_le_mul_left _ hm
  linarith only [du,bad u hu,congrArg (fun t => s*t) ep,mul_le_mul_of_nonneg_left au hm.le]

#print axioms dominates
end
end GlobalEnvZ.Crossing.Net
