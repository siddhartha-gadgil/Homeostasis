import WidthPeak
namespace GlobalEnvZ.Width
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {w : Budget} {u : V}

structure Rates where
  f : ℝ
  g : ℝ
  v : ℝ
  i : ℝ
  j : ℝ
  l : ℝ
  n : ℝ
  h : ℝ
  o : ℝ
  positive : 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ v ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ l ∧ 0 ≤ n ∧ 0 ≤ h ∧ 0 ≤ o

def drift (w : Budget) (r : Rates) (u : V) : V :=
  ![w.C*(u 3-u 0)+w.D*(u 1-u 0)-w.Q*(u 6-u 5),
    r.f*(u 0-u 1),
    r.g*(u 1-u 2)+r.v*(u 5-u 2)+r.i*(u 3-u 2),
    r.j*(u 2-u 3),
    r.l*(u 3-u 4)+r.n*(u 5-u 4)+r.h*(u 6-u 4),
    r.o*(u 4-u 5),
    w.B*(u 3-u 0)+w.K*(u 4-u 6)+w.d*(u 6-u 5)]

theorem regular (w : Budget) (r : Rates) (u : V) (i : Fin 7) (hi : i ≠ 0) (hj : i ≠ 6)
    (hu : ∀ j, u j ≤ u i) : drift w r u i ≤ 0 := by
  obtain ⟨f,g,v,a,b,l,n,h,o⟩ := r.positive
  have e (j) := sub_nonpos.mpr (hu j)
  fin_cases i <;> simp [drift] at hi hj ⊢
  · exact mul_nonpos_of_nonneg_of_nonpos f (e 0)
  · exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos g (e 1))
      (mul_nonpos_of_nonneg_of_nonpos v (e 5))) (mul_nonpos_of_nonneg_of_nonpos a (e 3))
  · exact mul_nonpos_of_nonneg_of_nonpos b (e 2)
  · exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos l (e 3))
      (mul_nonpos_of_nonneg_of_nonpos n (e 5))) (mul_nonpos_of_nonneg_of_nonpos h (e 6))
  · exact mul_nonpos_of_nonneg_of_nonpos o (e 4)

theorem drift_scale (w : Budget) (r : Rates) (u : V) (a c : ℝ) (i : Fin 7) :
    drift w r (fun j => (u j-a)/c) i = drift w r u i / c := by
  fin_cases i <;> simp [drift,div_eq_mul_inv] <;> ring

theorem no_gap (w : Budget) (r : Rates) (u : V) (i j : Fin 7)
    (pos : 0 < u i-u j) (mx : ∀ a b, u a-u b ≤ u i-u j)
    (eq : ∀ a b, u a-u b = u i-u j →
      drift w r u a-drift w r u b = w.m*(u i-u j)) : False := by
  let v : V := fun a => (u a-u j)/(u i-u j)
  have hi : v i = 1 := div_self pos.ne'
  have hj : v j = 0 := by simp [v]
  have lo (a) : 0 ≤ v a := div_nonneg (by linarith only [mx i a]) pos.le
  have up (a) : v a ≤ 1 := (div_le_one pos).mpr (mx a j)
  have step (a b) (ha : v a = 1) (hb : v b = 0) :
      drift w r v a - drift w r v b = w.m := by
    have ta := (div_eq_one_iff_eq pos.ne').mp ha
    have tb := (div_eq_zero_iff.mp hb).resolve_right pos.ne'
    unfold v
    rw [drift_scale,drift_scale,← sub_div,eq a b (by linarith),mul_div_cancel_right₀ _ pos.ne']
  have top (a) (ha : v a = 1) : drift w r v i = drift w r v a := by
    linarith only [step a j ha hj,step i j hi hj]
  have bot (b) (hb : v b = 0) : drift w r v j = drift w r v b := by
    linarith only [step i b hi hb,step i j hi hj]
  apply Peak.impossible (w := w) (u := v) (a := drift w r v i) (b := drift w r v j)
  refine ⟨lo,up,⟨i,hi⟩,⟨j,hj⟩,step i j hi hj,?_,?_,?_,?_,?_,?_⟩
  · intro a x y z
    rw [top a z]
    exact regular w r v a x y (fun b => z.symm ▸ up b)
  · intro a x y z
    rw [bot a z]
    have d := regular w r (fun b => (v b-0)/(-1)) a x y
      (fun b => by simp [z,lo b,div_eq_mul_inv])
    rw [drift_scale] at d
    simpa [div_eq_mul_inv] using d
  · intro e; rw [top 0 e]; simp [drift,e]
  · intro e; rw [bot 0 e]; simp [drift,e]
  · intro e; rw [top 6 e]; simp [drift,e]
  · intro e; rw [bot 6 e]; simp [drift,e]; ring

end
end GlobalEnvZ.Width
