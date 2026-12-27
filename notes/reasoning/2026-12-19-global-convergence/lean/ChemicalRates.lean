import SuccessRates

namespace GlobalEnvZ.Chemical
open Success
noncomputable section

def floorRate (C D F J K O : ℝ) :=
  max (F*(J+C)/(D+C)) (J*F*K/(D*O))

variable {A B C D F U J K O d g s δ I v : ℝ}

theorem bounds (q : Test A B C D F U J K O d g s δ)
    (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) (hj : 0 < J)
    (eq : d = K/D) (h : floorRate C D F J K O ≤ I+v) :
    let η := F/(D+C)
    0 < η ∧ η ≤ δ ∧ η*(D+C) = F ∧ η*(J+C) ≤ I+v ∧
    O+F*d ≤ (1+(I+v)/J)*O := by
  obtain ⟨u,w⟩ := max_le_iff.mp h
  have ho := hj.trans_le q.jo
  dsimp only
  refine ⟨by positivity,?_,div_mul_cancel₀ _ (by positivity),?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [q.cancel,mul_pos q.dp hc]
  · rw [div_mul_eq_mul_div]; exact u
  · rw [eq]
    rw [div_le_iff₀ (by positivity)] at w
    field_simp
    linarith only [w]

theorem floor_le {C D F J K O : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hf : 0 < F) (hj : 0 < J) (ho : J ≤ O) (hk : J+C ≤ K) :
    floorRate C D F J K O ≤ F*K/D := by
  have hp := hj.trans_le ho
  have ht := (add_pos hj hc).trans_le hk
  apply max_le
  · exact (div_le_div_of_nonneg_left (mul_pos hf (add_pos hj hc)).le hd
      (by linarith : D ≤ D+C)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk hf.le) hd.le)
  · field_simp
    exact ho

#print axioms bounds
#print axioms floor_le
end
end GlobalEnvZ.Chemical
