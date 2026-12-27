import NetMid
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fixed

def form (c h y X Y U D H : ℝ) :=
  (10+12*h+2*h*y)*H^2+235800*X^2+(130+206*c)*D^2+112070*U^2+
  59400*Y^2-(18000+2*h*y)*X*H-96320*X*Y-(57200+131*c)*Y*D-
  (59930-130*c)*U*D-3500*U*Y

set_option maxHeartbeats 2400000 in
theorem corners {c h y : ℝ} (hc : c = 300 ∨ c = 700) (hh : h = 80 ∨ h = 900)
    (hy : y = 0 ∨ y = 160) (X Y U D H : ℝ) : 0 ≤ form c h y X Y U D H := by
  have t : Pivots (10+12*h+2*h*y) 235800 (130+206*c) 112070 59400
      (18000+2*h*y) 96320 (57200+131*c) (59930-130*c) 3500 := by
    rcases hc with rfl|rfl <;> rcases hh with rfl|rfl <;> rcases hy with rfl|rfl <;>
      norm_num [Pivots]
  exact five t X Y U D H

theorem box {c h y : ℝ} (lc : 300 ≤ c) (uc : c ≤ 700) (lh : 80 ≤ h) (uh : h ≤ 900)
    (hy : y = 0 ∨ y = 160) (X Y U D H : ℝ) : 0 ≤ form c h y X Y U D H := by
  have row (s : ℝ) (hs : s = 80 ∨ s = 900) : 0 ≤ form c s y X Y U D H := by
    have l := mul_nonneg (sub_nonneg.mpr uc) (corners (Or.inl rfl) hs hy X Y U D H)
    have r := mul_nonneg (sub_nonneg.mpr lc) (corners (Or.inr rfl) hs hy X Y U D H)
    unfold form at l r ⊢
    linarith only [l,r]
  have l := mul_nonneg (sub_nonneg.mpr uh) (row 80 (Or.inl rfl))
  have r := mul_nonneg (sub_nonneg.mpr lh) (row 900 (Or.inr rfl))
  unfold form at l r ⊢
  linarith only [l,r]

theorem check {b y : ℝ} (hb : 3/5 ≤ b) (hp : Growth.PositiveSteady (rates b) 1 3.2 500 p)
    (a : Prices (rates b) p) (hy : y = 0 ∨ y = 160) : DonorVertex a 1 weights 340 y := by
  obtain ⟨_,_,_,lc,uc,lh,uh⟩ := moderate (by norm_num; exact hb) hp
  have d := a.bind
  have h := a.remove
  norm_num [rates] at d h
  have pd : 0 < b*p 3 := mul_pos (by linarith) (hp.1 3)
  have ph : 0 < 2*p 0 := mul_pos (by norm_num) (hp.1 0)
  intro X Y U D H
  have l := box (c := a.c) (h := a.h) (le_of_mul_le_mul_right (by linarith) pd)
    (le_of_mul_le_mul_right (by linarith) pd) (le_of_mul_le_mul_right (by linarith) ph)
    (le_of_mul_le_mul_right (by linarith) ph) hy X Y U D H
  unfold form at l
  norm_num [donorLoss,Prices.last,rates,weights]
  linarith only [l,mul_nonneg (mul_nonneg a.cp.le (sub_nonneg.mpr hb)) (sq_nonneg D)]

end Fixed
#print axioms Fixed.check
end
end GlobalEnvZ.Crossing.Net
