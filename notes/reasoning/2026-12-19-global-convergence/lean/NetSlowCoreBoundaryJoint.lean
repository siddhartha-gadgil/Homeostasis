import NetSlowCoreBoundaryOrder
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

theorem closed_weights (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k 0 E R p) :
    Nonempty (Crossing.Weights k 0 p) := by
  let u := k 1*(k 3+k 4)
  let r := u + k 2*k 4
  have up := mul_pos (hk 1) (add_pos (hk 3) (hk 4))
  have ap := mul_pos (mul_pos (hk 2) (hk 4)) (hk 0)
  have b := mul_pos (hk 8) (hp.1 6)
  refine ⟨r,u,k 1*k 3,_,up,div_pos ap b,?_,?_,?_⟩
  · unfold r u; ring
  · unfold u; ring
  rw [div_mul_cancel₀ _ b.ne']
  unfold r
  ring

theorem closed_side (hk : ∀ i, 0 < k i) (tp : envzCons p = ![E,R])
    (hp : Growth.PositiveSteady k 0 E R p) (h : Support k 0 E R S)
    (pos : ∀ x ∈ S, 0 < x 0) (hs : s ≠ 0)
    (side : ∀ x ∈ S, 0 ≤ s*(x 7-p 7)) : p ∈ S := by
  obtain ⟨b⟩ := closed_weights hk hp
  obtain ⟨w⟩ := Crossing.params hk
  have eq := b.balance (E := E) (R := R) p
  rw [show velocity k 0 E R p = 0 from funext hp.2] at eq
  have zero : b.K = 0 := by
    simp [Crossing.Weights.L,V,(hp.1 7).ne'] at eq
    exact eq
  obtain ⟨x,hx,_,d⟩ := Crossing.peak h b.test s p
  have sc (y : Species) : b.L (s • y) = s * b.L y := by
    simp only [Crossing.Weights.L,V,Pi.smul_apply,smul_eq_mul]; ring
  rw [sc,b.balance,zero,mul_zero,zero_mul,zero_mul,sub_zero,zero_add] at d
  have l := (mul_pos (mul_pos b.lp (hk 8)) (pos x hx)).ne'
  have y := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_left hs)).resolve_left l)
  have nv : V (s • (x-p)) ≤ 0 := order hk le_rfl tp hp h w side x hx 0
  have a : x = p := by
    apply contact hk le_rfl tp hp h hs side hx
    apply le_antisymm nv
    simpa only [V,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,y,sub_self,mul_zero,zero_add] using side x hx
  exact a ▸ hx

theorem joint (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (tp : envzCons p = ![E,R])
    (pos : ∀ x ∈ S, 0 < x 0)
    (hp : Growth.PositiveSteady k m E R p) (h : Support k m E R S) (hs : s ≠ 0)
    (out : p ∉ S) : ∃ x ∈ S, 0 < Crossing.signal k p s x := by
  have test : Test (fun x => x 7) := ⟨continuous_apply _,fun _ _ d => hasDerivAt_pi.mp d _⟩
  obtain ⟨x,hx,mx,d⟩ := peak h test s p
  have a : 0 < s*(x 7-p 7) := by
    by_contra! bad
    apply out
    rcases hm.eq_or_lt with z|z
    · subst m
      apply closed_side hk tp hp h pos (neg_ne_zero.mpr hs)
      intro y hy
      have l : s*(y 7-p 7) ≤ s*(x 7-p 7) := mx y hy
      rw [neg_mul]
      exact neg_nonneg.mpr (l.trans bad)
    apply Crossing.one_side hk z he hp h (neg_ne_zero.mpr hs)
    intro y hy
    have l : s*(y 7-p 7) ≤ s*(x 7-p 7) := mx y hy
    rw [neg_mul]
    exact neg_nonneg.mpr (l.trans bad)
  have e : velocity k m E R p 7 = 0 := hp.2 7
  have b : s*(Crossing.flux k x-Crossing.flux k p) = (k 9+k 10+m)*(s*(x 7-p 7)) := by
    change s * velocity k m E R x 7 = 0 at d
    simp [velocity,envz_field,Crossing.flux,-mul_eq_zero] at d e ⊢
    linarith only [d,congrArg (fun a => s*a) e]
  exact ⟨x,hx,lt_min a (b.symm ▸ mul_pos (add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm) a)⟩

#print axioms closed_side
#print axioms joint
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
