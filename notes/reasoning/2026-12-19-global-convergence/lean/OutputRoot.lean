import RegulatorReserve

namespace GlobalEnvZ.Output
noncomputable section

/-- Fixed output leaves one strictly increasing scalar equation in
the concentration of the transfer complex. -/
def load (A B H Q L d c : ℝ) := A*c+B*(Q*c/(L-c))+H*(c-d)

variable {A B H Q L d c E : ℝ}

theorem increasing (ha : 0 < A) (hb : 0 < B) (hh : 0 < H) (hq : 0 < Q)
    (hl : 0 < L) (d : ℝ) : StrictMonoOn (load A B H Q L d) (Set.Iio L) := by
  intro x hx y hy h
  have px := sub_pos.mpr (show x < L from hx)
  have py := sub_pos.mpr (show y < L from hy)
  have lt : Q*x/(L-x) < Q*y/(L-y) := by
    rw [div_lt_div_iff₀ px py]
    linarith only [mul_lt_mul_of_pos_left h (mul_pos hq hl)]
  unfold load
  exact add_lt_add (add_lt_add (mul_lt_mul_of_pos_left h ha)
    (mul_lt_mul_of_pos_left lt hb)) (mul_lt_mul_of_pos_left (show x-d < y-d by linarith) hh)

theorem root (ha : 0 < A) (hb : 0 < B) (hh : 0 < H) (hq : 0 < Q)
    (hd : 0 < d) (hl : d < L) (he : load A B H Q L d d < E) :
    ∃! c, d < c ∧ c < L ∧ load A B H Q L d c = E := by
  let f := fun t => (A*t+H*(t-d)-E)*(L-t)+B*(Q*t)
  have fd : f d < 0 := by
    unfold load at he
    rw [← mul_div_assoc] at he
    have hu : B*(Q*d)/(L-d) < E-A*d := by linarith
    unfold f
    linarith only [(div_lt_iff₀ (sub_pos.mpr hl)).mp hu]
  have fl : 0 < f L := by
    have hp := hd.trans hl
    simpa [f] using mul_pos hb (mul_pos hq hp)
  obtain ⟨c,⟨lo,hi⟩,eq⟩ := intermediate_value_Icc hl.le
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨fd.le,fl.le⟩)
  have lc := lo.lt_of_ne (by rintro rfl; linarith)
  have hc := hi.lt_of_ne (by rintro rfl; linarith)
  have h : load A B H Q L d c = E := by
    unfold load
    rw [← mul_div_assoc]
    have hw : B*(Q*c)/(L-c) = E-A*c-H*(c-d) := by
      rw [div_eq_iff (sub_pos.mpr hc).ne']
      unfold f at eq
      linarith
    linarith
  refine ⟨c,⟨lc,hc,h⟩,?_⟩
  rintro w ⟨_,hw,eq'⟩
  exact (increasing ha hb hh hq (hd.trans hl) d).injOn hw hc (eq'.trans h.symm)

#print axioms root
end
end GlobalEnvZ.Output
