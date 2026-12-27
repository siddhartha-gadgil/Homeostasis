import ResidenceIndependent
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

theorem phosphorylation (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (ht : independentTest k (f*R) (k 4)) :
    Cut.ClassGlobal k m E R := by
  apply independent k m E R f x hk hm hE hx tx hR hf lo hi _ (hk 4) _ ht
  unfold delay
  rw [mul_add,← mul_div_assoc]
  have hp : 1 ≤ k 4*(k 2+k 3+k 4)/(k 2*k 4) := by
    rw [le_div_iff₀ (mul_pos (hk 2) (hk 4))]
    linarith only [mul_pos (hk 4) (hk 3),sq_nonneg (k 4)]
  exact hp.trans (le_add_of_nonneg_right (mul_pos (hk 4) (one_div_pos.mpr (hk 7))).le)

theorem bottleneck (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (M : ℝ) (hmj : M = k 4 ∨ M = k 7)
    (hord : (M ≤ k 9 ∧ M+k 8*(f*R) ≤ 2*k 0 ∧ k 8*(f*R) ≤ k 0) ∨
      (M ≤ k 9+k 10 ∧ M+2*(k 8*(f*R)) ≤ k 0)) :
    Cut.ClassGlobal k m E R := by
  have mp : 0 < M := by rcases hmj with rfl|rfl <;> apply hk
  have test : independentTest k (f*R) M := by
    let K := k 9+k 10
    let H := k 8*(f*R)
    have hK : 0 < K := add_pos (hk 9) (hk 10)
    have hr : 0 < R := by linarith
    have hfp : 0 < f := by linarith
    have hp : 0 < H := mul_pos (hk 8) (mul_pos hfp hr)
    have hH : H ≤ k 0 := by
      rcases hord with h|h
      · exact h.2.2
      have h2 : M+2*H ≤ k 0 := h.2
      linarith
    have hp₁ : H*k 10 ≤ k 0*K := mul_le_mul hH
      (le_add_of_nonneg_left (hk 9).le) (hk 10).le (hk 0).le
    have hd := mul_pos (hk 0) hK
    refine ⟨(div_le_one hd).mpr hp₁,?_⟩
    change H*k 10/(k 0*K)+M*((K+H)/(k 0*K))+max 0 ((k 10+M)/K-1) ≤ 2.1
    rw [← mul_div_assoc,← add_div]
    rcases hord with ⟨hn,ha,_⟩|⟨hn,ha⟩
    · have hu : k 10+M ≤ K := by unfold K; linarith
      rw [max_eq_left (sub_nonpos.mpr ((div_le_one hK).mpr hu)),add_zero,div_le_iff₀ hd]
      change M+H ≤ 2*k 0 at ha
      linarith only [mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_right ha hK.le,hd]
    have hu : k 10+M ≤ 2*K := by unfold K; linarith [hk 9]
    have he : max 0 ((k 10+M)/K-1) ≤ 1 :=
      max_le zero_le_one (by rw [sub_le_iff_le_add,div_le_iff₀ hK]; linarith only [hu])
    have hb : (H*k 10+M*(K+H))/(k 0*K) ≤ 1 := by
      rw [div_le_one hd]
      change M+2*H ≤ k 0 at ha
      linarith only [mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_right ha hK.le]
    linarith only [hb,he]
  rcases hmj with rfl|rfl
  · exact phosphorylation k m E R f x hk hm hE hx tx hR hf lo hi test
  apply independent k m E R f x hk hm hE hx tx hR hf lo hi _ (hk 7) _ test
  unfold delay
  rw [mul_add,mul_one_div,div_self (hk 7).ne']
  exact le_add_of_nonneg_left (mul_pos (hk 7) (div_pos (add_pos (add_pos (hk 2) (hk 3))
    (hk 4)) (mul_pos (hk 2) (hk 4)))).le

theorem three_rates (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (hF : k 4 ≤ k 0) (hH : k 8*(f*R) ≤ k 0) (hN : k 4 ≤ k 9) :
    Cut.ClassGlobal k m E R := by
  exact bottleneck k m E R f x hk hm hE hx tx hR hf lo hi _ (Or.inl rfl)
    (Or.inl ⟨hN,by linarith only [hF,hH],hH⟩)

#print axioms phosphorylation
#print axioms bottleneck
#print axioms three_rates
end
end GlobalEnvZ.Residence
