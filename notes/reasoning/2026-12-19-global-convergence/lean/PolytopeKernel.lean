import PolytopeSupport

namespace GlobalEnvZ.Ball
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
noncomputable section

def operator (B D O J L G H M U : ℝ) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := frozen B D O J L G H M U
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [frozen,base,direction] <;> ring!
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp [frozen,base,direction] <;> ring! }

private theorem scalar {a z t h c r B D O J G H M U : ℝ}
    (hb : 0 < B) (hd : 0 < D) (ho : 0 < O) (hj : 0 < J) (hg : 0 ≤ G)
    (hh : 0 < H) (hm : 0 < M) (hu : 0 ≤ U)
    (e₀ : B*z-2*a+2*O*h-M*(-h-c-r) = 0)
    (e₁ : a+D*t+J*c-2*B*z = 0)
    (e₂ : B*z-2*D*t = 0)
    (e₃ : a-2*O*h+M*(-h-c-r) = 0)
    (e₄ : -(D+J)*c+G*(-a-z-t-h-c)+H*r-U*c = 0)
    (e₅ : O*h+D*c-G*(-a-z-t-h-c)-H*r+U*c = 0) :
    a = 0 ∧ z = 0 ∧ t = 0 ∧ h = 0 ∧ c = 0 ∧ r = 0 := by
  have hy : -h-c-r = 0 := (mul_eq_zero.mp (show M*(-h-c-r) = 0 by linarith)).resolve_left hm.ne'
  have hz : B*z = a := by linarith
  have ht : 2*D*t = a := by linarith
  have hc : 2*J*c = a := by linarith
  have hf : 2*O*h = a := by linarith
  have ha : a = 0 := by
    rcases lt_trichotomy 0 a with hp|hp|hp
    · have hz' := pos_of_mul_pos_right (hz.symm ▸ hp : 0 < B*z) hb.le
      have ht' := pos_of_mul_pos_right (ht.symm ▸ hp : 0 < 2*D*t) (by positivity)
      have hc' := pos_of_mul_pos_right (hc.symm ▸ hp : 0 < 2*J*c) (by positivity)
      have hf' := pos_of_mul_pos_right (hf.symm ▸ hp : 0 < 2*O*h) (by positivity)
      linarith only [e₄,mul_nonpos_of_nonneg_of_nonpos hg (show -a-z-t-h-c ≤ 0 by linarith),
        mul_neg_of_pos_of_neg hh (show r < 0 by linarith),mul_nonneg hu hc'.le,
        mul_pos (add_pos hd hj) hc']
    · exact hp.symm
    · have hz' := neg_of_mul_neg_right (hz.symm ▸ hp : B*z < 0) hb.le
      have ht' := neg_of_mul_neg_right (ht.symm ▸ hp : 2*D*t < 0) (by positivity)
      have hc' := neg_of_mul_neg_right (hc.symm ▸ hp : 2*J*c < 0) (by positivity)
      have hf' := neg_of_mul_neg_right (hf.symm ▸ hp : 2*O*h < 0) (by positivity)
      linarith only [e₄,mul_nonneg hg (show 0 ≤ -a-z-t-h-c by linarith),
        mul_pos hh (show 0 < r by linarith),mul_nonpos_of_nonneg_of_nonpos hu hc'.le,
        mul_neg_of_pos_of_neg (add_pos hd hj) hc']
  rw [ha] at hz ht hc hf
  have h₁ := (mul_eq_zero.mp hz).resolve_left hb.ne'
  have h₂ := (mul_eq_zero.mp ht).resolve_left (by positivity)
  have h₃ := (mul_eq_zero.mp hf).resolve_left (by positivity)
  have h₄ := (mul_eq_zero.mp hc).resolve_left (by positivity)
  exact ⟨ha,h₁,h₂,h₃,h₄,by linarith⟩

theorem injective {B D O J G H M U : ℝ}
    (hb : 0 < B) (hd : 0 < D) (ho : 0 < O) (hj : 0 < J) (hg : 0 ≤ G)
    (hh : 0 < H) (hm : 0 < M) (hu : 0 ≤ U) :
    Function.Injective (operator B D O J 1 G H M U) := by
  intro x y he
  have hz := sub_eq_zero.mpr he
  rw [← map_sub] at hz
  apply sub_eq_zero.mp
  generalize x-y = w at *
  change frozen B D O J 1 G H M U w = 0 at hz
  have e := fun i => congrFun hz i
  simp [Fin.forall_fin_succ,frozen,base,direction,-mul_eq_zero] at e
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := e
  have h := scalar (a := w 0) (z := w 1) (t := w 2) (h := w 3) (c := w 4) (r := w 5)
    hb hd ho hj hg hh hm hu (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  ext i
  fin_cases i <;> simp [h]

#print axioms injective
end
end GlobalEnvZ.Ball
