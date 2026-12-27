import NetFixed
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fixed

def form (c h y X Y U D H : ℝ) :=
  (10+12*h+2*h*y)*H^2+524000*X^2+(130+3402*c)*D^2+122550*U^2+
  67500*Y^2-(40000+2*h*y)*X*H-150500*X*Y-(65000+131*c)*Y*D-
  (65130-130*c)*U*D-1000*U*Y

set_option maxHeartbeats 2400000 in
theorem corners {c h y : ℝ} (hc : c = 300 ∨ c = 500) (hh : h = 100 ∨ h = 700)
    (hy : y = 0 ∨ y = 160) (X Y U D H : ℝ) : 0 ≤ form c h y X Y U D H := by
  have t : Pivots (10+12*h+2*h*y) 524000 (130+3402*c) 122550 67500
      (40000+2*h*y) 150500 (65000+131*c) (65130-130*c) 1000 := by
    rcases hc with rfl|rfl <;> rcases hh with rfl|rfl <;> rcases hy with rfl|rfl <;>
      norm_num [Pivots]
  exact five t X Y U D H

theorem box {c h y : ℝ} (lc : 300 ≤ c) (uc : c ≤ 500) (lh : 100 ≤ h) (uh : h ≤ 700)
    (hy : y = 0 ∨ y = 160) (X Y U D H : ℝ) : 0 ≤ form c h y X Y U D H := by
  have row (s : ℝ) (hs : s = 100 ∨ s = 700) : 0 ≤ form c s y X Y U D H := by
    have l := mul_nonneg (sub_nonneg.mpr uc) (corners (Or.inl rfl) hs hy X Y U D H)
    have r := mul_nonneg (sub_nonneg.mpr lc) (corners (Or.inr rfl) hs hy X Y U D H)
    unfold form at l r ⊢
    linarith only [l,r]
  have l := mul_nonneg (sub_nonneg.mpr uh) (row 100 (Or.inl rfl))
  have r := mul_nonneg (sub_nonneg.mpr lh) (row 700 (Or.inr rfl))
  unfold form at l r ⊢
  linarith only [l,r]

theorem check {b y : ℝ} (hb : 10 ≤ b) (hp : Growth.PositiveSteady (rates b) 1 3.2 500 p)
    (a : Prices (rates b) p) (hy : y = 0 ∨ y = 160) : DonorVertex a 1 weights 340 y := by
  obtain ⟨_,_,_,lc,uc,lh,uh⟩ := range hb hp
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
