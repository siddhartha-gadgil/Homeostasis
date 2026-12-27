import SuccessRates

/-! The two capture inequalities, in units of inverse time. -/
namespace GlobalEnvZ.Nucleotide
open Nine
noncomputable section

variable {A B C D F I J K O U G q : ℝ}

def f (C D F J : ℝ) := C*F/(D+F-J)
def δ (D F J q : ℝ) := q*F/(D+F-J)
def d (C D F K : ℝ) := C/(D+F-K+C)

structure Capture (C D F I J O G q : ℝ) : Prop where
  low : 1-J/O ≤ q
  high : q ≤ 2
  free : f C D F J ≤ I+(q-1)*(G/q-J)
  atp : 0 ≤ (q-δ D F J q)*I+(q-1-δ D F J q)*(G-q*J)

structure Order (A B C D F I J K O : ℝ) : Prop where
  base : Success.Order A B C D F (F*K/D) J K O
  hi : 0 < I
  jo : J ≤ O/2
  delivered : F*d C D F K ≤ J

variable (h : Order A B C D F I J K O)
include h

theorem Order.den : 2*F < D+F-J := by
  linarith [h.base.off,h.base.jk,h.base.transfer,h.base.ok,h.base.j]

theorem Order.delta (hq : 0 < q) :
    0 < δ D F J q ∧ 2*δ D F J q < q ∧ δ D F J q * (D+F-J) = q*F := by
  have hf := h.base.f
  have hd : 0 < D+F-J := by linarith [h.den]
  unfold δ
  refine ⟨div_pos (mul_pos hq hf) hd,?_,div_mul_cancel₀ _ hd.ne'⟩
  rw [← mul_div_assoc,div_lt_iff₀ hd]
  linarith only [mul_lt_mul_of_pos_left h.den hq]

theorem Order.low : 1/2 ≤ 1-J/O ∧ 1-J/O ≤ 1 := by
  have ho := h.base.j.trans_le h.base.jo
  have hu : J/O ≤ 1/2 := (div_le_iff₀ ho).mpr (by linarith [h.jo])
  have := div_pos h.base.j ho
  constructor <;> linarith

theorem Order.all_capture (hi : f C D F J ≤ I) (G : ℝ) :
    ∃ q, Capture C D F I J O G q := by
  have hj := h.base.j
  have pi := h.hi
  by_cases hg : G ≤ J
  · have ⟨p,l,_⟩ := h.delta one_pos
    refine ⟨1,h.low.2,by norm_num,by simpa using hi,?_⟩
    linarith only [mul_nonneg (show 0 ≤ 1-δ D F J 1 by linarith) pi.le,
      mul_nonneg p.le (sub_nonneg.mpr hg)]
  by_cases hu : G ≤ 2*J
  · have pl : 1 ≤ G/J := (le_div_iff₀ hj).mpr (by linarith)
    have eq : G/J*J = G := div_mul_cancel₀ _ hj.ne'
    have ⟨_,l,_⟩ := h.delta (zero_lt_one.trans_le pl)
    refine ⟨G/J,h.low.2.trans pl,(div_le_iff₀ hj).mpr hu,?_,?_⟩
    · rw [show G/(G/J) = J by rw [div_eq_iff (zero_lt_one.trans_le pl).ne',mul_comm,eq],
        sub_self,mul_zero,add_zero]
      exact hi
    · rw [eq,sub_self,mul_zero,add_zero]
      exact mul_nonneg (by linarith) pi.le
  · have ⟨_,l,_⟩ := h.delta (by norm_num : (0:ℝ) < 2)
    refine ⟨2,by linarith [h.low.2],le_rfl,by linarith,?_⟩
    exact add_nonneg (mul_nonneg (by linarith) pi.le)
      (mul_nonneg (by linarith) (by linarith))

theorem Order.free_slack (v : Capture C D F I J O G q) :
    δ D F J q*C ≤ q*I+(q-1)*(G-q*J) := by
  have qp : 0 < q := by linarith [h.low.1,v.low]
  have eq : δ D F J q*C = q*f C D F J := by unfold δ f; ring
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_left v.free qp.le)
  exact le_of_eq (by field_simp)

#print axioms Order.all_capture
#print axioms Order.free_slack
end
end GlobalEnvZ.Nucleotide
