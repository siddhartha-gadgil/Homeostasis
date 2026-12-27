import OutputFormula
namespace GlobalEnvZ.Output
open Nine Regulator
noncomputable section
variable {k : Nine.Rates} {m E R u v : ℝ}

theorem floor_strict (hp : ∀ i, 0 < k i) (hm : 0 < m)
    (hu : 0 < u) (huv : u < v) (hv : floorC k m v < R-v) :
    cost k m R u (floorC k m u) < cost k m R v (floorC k m v) := by
  have := time_pos hp hm
  have := hp 5
  have := hp 6
  have := hp 7
  have le : floorC k m u < floorC k m v :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huv hm) (hp 7)
  have pd := (show 0 < floorC k m u from div_pos (mul_pos hm hu) (hp 7)).trans le
  unfold cost load
  simp only [sub_self,mul_zero,add_zero]
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left le (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left le.le (by positivity))
    (sub_pos.mpr hv) (by linarith)

theorem ceiling (hp : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) :
    ∃ v, 0 < v ∧ floorC k m v < R-v ∧ cost k m R v (floorC k m v) = E ∧
      (∀ u, 0 < u → (feasible k m E R u ↔ u < v)) ∧
      bindingAt k m E R v = 0 ∧ ContinuousAt (bindingAt k m E R) v := by
  have := time_pos hp hm
  have := hp 5
  have := hp 6
  have hj := hp 7
  let A := 1+timeCost k m*(k 7+m)
  let P := (1+timeCost k m*m)*((k 6+k 7+m)/k 5)
  let L := k 7*R/(k 7+m)
  let f := fun w => (A*floorC k m w-E)*(R-w-floorC k m w)+P*floorC k m w
  have pl : 0 < L := by unfold L; positivity
  have p : 0 < P := by unfold P; positivity
  have eL : R-L-floorC k m L = 0 := by
    unfold floorC L
    field_simp
    ring
  have f0 : f 0 < 0 := by simpa [f,floorC] using neg_neg_of_pos (mul_pos he hr)
  have fl : 0 < f L := by
    unfold f
    rw [eL,mul_zero,zero_add]
    exact mul_pos p (div_pos (mul_pos hm pl) hj)
  obtain ⟨v,⟨lo,hi⟩,eq⟩ := intermediate_value_Icc pl.le
    (show ContinuousOn f _ by unfold f floorC; fun_prop)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨f0.le,fl.le⟩)
  have pv := lo.lt_of_ne (by rintro rfl; linarith)
  have vl := hi.lt_of_ne (by rintro rfl; linarith)
  have vc : floorC k m v < R-v := by
    have d : floorC k m v < floorC k m L :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left vl hm) hj
    linarith only [d,vl,eL]
  have ev : cost k m R v (floorC k m v) = E := by
    unfold cost load
    simp only [sub_self,mul_zero,add_zero]
    rw [← mul_div_assoc,← mul_assoc]
    change A*_+P*_/ _ = E
    rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff (sub_pos.mpr vc).ne']
    unfold f at eq
    linarith only [eq]
  refine ⟨v,pv,vc,ev,?_,endpoint hp hm pv vc ev⟩
  intro u hu
  constructor
  · intro h
    by_contra! hn
    exact (feasible_down hp hm pv hn h).2.ne ev
  · intro huv
    have d : floorC k m u < floorC k m v :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huv hm) hj
    exact ⟨by linarith only [vc,huv,d],(floor_strict hp hm hu huv vc).trans_eq ev⟩

#print axioms ceiling
end
end GlobalEnvZ.Output
