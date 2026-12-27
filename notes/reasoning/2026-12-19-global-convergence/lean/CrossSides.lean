import CrossBalance
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


theorem one_side (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (h : Support k m E R S)
    (hs : s ≠ 0) (side : ∀ x ∈ S, 0 ≤ s*(x 7-p 7)) : p ∈ S := by
  obtain ⟨b⟩ := weights hk hm hp
  obtain ⟨w⟩ := params hk
  have eq := b.balance (E := E) (R := R) p
  rw [show velocity k m E R p = 0 from funext hp.2,sub_self,mul_zero,add_zero] at eq
  have z : b.L 0 = 0 := by simp [Weights.L,V]
  rw [z] at eq
  have kp : 0 < b.K := by
    have vp : 0 < V p := add_pos (hp.1 6) (hp.1 7)
    exact pos_of_mul_pos_left ((sub_eq_zero.mp eq.symm) ▸
      mul_pos (mul_pos b.up hm) (add_pos he vp)) (hp.1 7).le
  obtain ⟨x,hx,_,d⟩ := peak h b.test s p
  have sc (y : Species) : b.L (s • y) = s * b.L y := by
    simp only [Weights.L,V,Pi.smul_apply,smul_eq_mul]; ring
  rw [sc,b.balance] at d
  have v : V (s • (x-p)) ≤ 0 := order hk hm hp h w side x hx 0
  have nv : s*(V x-V p) ≤ 0 := by
    simp only [V,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at v
    unfold V; linarith only [v]
  have y : s*(x 6-p 6) ≤ 0 := by unfold V at nv; linarith only [nv,side x hx]
  have low : 0 ≤ s*(V x-V p) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos b.up hm)
    linarith only [d,congrArg (fun a => s*a) eq,mul_nonneg kp.le (side x hx),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_pos b.lp (hk 8)).le (h.nn x hx 0)) y]
  have e : x = p := by
    apply contact hk hm hp h hs side hx
    simp only [V,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    unfold V at low nv
    linarith only [low,nv]
  exact e ▸ hx

def flux (k : Nine.Rates) (x : Species) := k 8*x 0*x 6

theorem flux_side (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (h : Support k m E R S)
    (hs : s ≠ 0) (side : ∀ x ∈ S, 0 ≤ s*(flux k x-flux k p)) : p ∈ S := by
  apply one_side hk hm he hp h hs
  have test : Test (fun x => x 7) := ⟨continuous_apply _,fun _ _ d => hasDerivAt_pi.mp d _⟩
  obtain ⟨x,hx,mx,d⟩ := peak h test (-s) p
  have e := hp.2 7
  change velocity k m E R p 7 = 0 at e
  have a : (k 9+k 10+m) * (s*(x 7-p 7)) = s*(flux k x-flux k p) := by
    change -s * velocity k m E R x 7 = 0 at d
    simp [velocity,envz_field,flux,-mul_eq_zero] at d e ⊢
    linarith only [d,congrArg (fun a => s*a) e]
  have b : 0 ≤ s*(x 7-p 7) := nonneg_of_mul_nonneg_right
    (a.symm ▸ side x hx) (add_pos (add_pos (hk 9) (hk 10)) hm)
  intro y hy
  have l : -s*(y 7-p 7) ≤ -s*(x 7-p 7) := mx y hy
  linarith only [l,b]

#print axioms one_side
#print axioms flux_side
end
end GlobalEnvZ.Crossing
