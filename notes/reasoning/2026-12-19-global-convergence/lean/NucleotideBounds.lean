import NucleotideRates

namespace GlobalEnvZ.Nucleotide
open Nine
noncomputable section
variable {A B C D F I J K O G q : ℝ}

def γ (B J K q : ℝ) := q*J/(B-4*K/3)
def σ (B C D F J K q : ℝ) := C*γ B J K q/(D+F-K)

structure Test (A B C D F I J K O G q g s r : ℝ) : Prop where
  qp : 0 < q
  rp : 0 < r
  lt : r < q
  cancel : r*(D+F-J) = q*F
  gp : 0 < g
  sp : 0 < s
  small : g+s < 1
  bind : B*g ≤ K
  cost : 2*(g+D/(D+F)*s) ≤ O/K
  free : q*J+D*s ≤ (B+C+q*J-K)*g
  atp : C*g ≤ (D+F-K)*s
  supply : q*J ≤ A
  jd : q*J ≤ D
  slack : r*C ≤ q*I+(q-1)*(G-q*J)
  tslack : 0 ≤ (q-r)*I+(q-1-r)*(G-q*J)
  tilt : q*J*s ≤ C*(1-s)

theorem bounds (h : Order A B C D F I J K O) (v : Capture C D F I J O G q) :
    Test A B C D F I J K O G q (γ B J K q) (σ B C D F J K q) (δ D F J q) := by
  have qp : 0 < q := by linarith [h.low.1,v.low]
  obtain ⟨pr,hr,er⟩ := h.delta qp
  have w := h.base
  have ho := w.j.trans_le w.jo
  have hk := ho.trans w.ok
  have hd : 0 < D := by linarith [w.off]
  have hf := w.f
  have hc := w.c
  have hj := w.j
  have hden : 0 < B-4*K/3 := by linarith [w.fast]
  have ht : 0 < D+F-K := by linarith [w.off]
  let g := γ B J K q
  let s := σ B C D F J K q
  have hg : 0 < g := div_pos (mul_pos qp hj) hden
  have hs : 0 < s := div_pos (mul_pos hc hg) ht
  have eg : (B-4*K/3)*g = q*J := mul_div_cancel₀ _ hden.ne'
  have es : (D+F-K)*s = C*g := mul_div_cancel₀ _ ht.ne'
  have qj := mul_le_mul_of_nonneg_right v.high hj.le
  have sg : s ≤ g/3 := by
    have hw : C ≤ (D+F-K)/3 := by linarith [w.off,w.slow]
    apply le_of_mul_le_mul_left _ ht
    linarith only [es,mul_le_mul_of_nonneg_right hw hg.le]
  have kg : K*g ≤ 6*J/11 := by
    linarith only [eg,qj,mul_le_mul_of_nonneg_right w.fast hg.le]
  have cg : g ≤ 3/11*(O/K) := by field_simp; linarith only [kg,h.jo]
  have oc : O/K < 1 := (div_lt_one hk).mpr w.ok
  have sm : g+s < 1 := by linarith
  refine ⟨qp,pr,by linarith,er,hg,hs,sm,?_,?_,?_,es.ge,?_,?_,h.free_slack v,v.atp,?_⟩
  · change B*g ≤ K
    linarith only [eg,kg,qj,w.jk,hj]
  · change 2*(g+D/(D+F)*s) ≤ O/K
    have hw : D/(D+F) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith only [cg,sg,mul_le_mul_of_nonneg_right hw hs.le,hg]
  · change q*J+D*s ≤ (B+C+q*J-K)*g
    linarith only [eg,es,mul_le_mul_of_nonneg_left sg hk.le,mul_pos hf hs,
      mul_pos (mul_pos qp hj) hg]
  · linarith [w.supply,w.jo]
  · linarith [w.off,w.jk]
  · change q*J*s ≤ C*(1-s)
    linarith only [mul_le_mul_of_nonneg_right (show q*J ≤ D+F-K by linarith [w.off,w.jk]) hs.le,
      es,mul_le_mul_of_nonneg_left sm.le hc.le]

theorem geometry (h : Order A B C D F I J K O) :
    Success.Test A B C D F (F*K/D) J K O (d C D F K)
      ((1+F/D)*J/(B-4*K/3)) (C*((1+F/D)*J/(B-4*K/3))/(D+F-K)) (F/D) := by
  have w := h.base
  have ht := w.test
  have hk := (w.j.trans_le w.jo).trans w.ok
  have hd : 0 < D := by linarith [w.off]
  have hf := w.f
  have hc := w.c
  have hb : 0 < B := by linarith [w.fast]
  have den : 0 < D+F-K+C := by linarith [w.off]
  have hp : 0 < d C D F K := div_pos hc den
  have eq : d C D F K*(D+F-K+C) = C := div_mul_cancel₀ _ den.ne'
  have hu : d C D F K ≤ 1/4 := by
    unfold d
    rw [div_le_iff₀ den]
    linarith [w.off,w.slow]
  have le : d C D F K ≤ K/D := by
    unfold d
    rw [div_le_div_iff₀ den hd]
    linarith only [mul_le_mul_of_nonneg_right w.slow hd.le,mul_le_mul_of_nonneg_left w.off hk.le,
      mul_pos hk hf,mul_pos hk hc,mul_pos hk hk]
  refine { ht with width := ⟨hp,by linarith⟩
                   delivered := (mul_le_mul_of_nonneg_left le hf.le).trans ht.delivered
                   inward := ht.inward.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le)
                   corner := ?_ }
  rcases max_choice (C/d C D F K) (cap A B C D F K O) with e|e <;> rw [e]
  · rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [eq]
  · have ho := w.j.trans_le w.jo
    have ha : 0 < A := by linarith [w.supply,w.j]
    have pc : 0 ≤ cap A B C D F K O := by unfold cap; positivity
    have r : cap A B C D F K O ≤ D+F-K := by linarith [w.reserve,w.off,w.j]
    exact (mul_le_of_le_one_left pc (by linarith only [hp])).trans r

#print axioms bounds
#print axioms geometry
end
end GlobalEnvZ.Nucleotide
