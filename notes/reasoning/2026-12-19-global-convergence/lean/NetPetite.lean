import NetNormal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

def Aid (k : Nine.Rates) (w j t : ℝ) :=
  0 ≤ w ∧ w ≤ 150 ∧ 0 ≤ j ∧ j ≤ k 10 ∧
  ((j = k 10 ∧ t = 0) ∨ (w = 150 ∧ t = 100))

theorem petite (band : Region k n) {u : ℝ} (pu : 0 < u) :
    ∃ w t : ℝ, Aid k w (w*u) t := by
  rcases le_total (k 10/u) 150 with l|l
  · have e := div_mul_cancel₀ (k 10) pu.ne'
    exact ⟨k 10/u,0,div_nonneg (band.pos 10).le pu.le,l,e.symm ▸ (band.pos 10).le,e.le,
      Or.inl ⟨e,rfl⟩⟩
  exact ⟨150,100,by norm_num,le_rfl,by positivity,(le_div_iff₀ pu).mp l,Or.inr ⟨rfl,rfl⟩⟩

theorem margin (band : Region k n) {w j t : ℝ} (aid : Aid k w j t) (X Y H : ℝ) :
    (w*(k 9+k 10-k 1)+j-1400*k 0)*X*H+w*k 1*Y*H ≤
      550*X^2+5*Y^2+(w*(k 9+k 10+1+k 0)+j-t)*H^2 := by
  obtain ⟨nw,uw,nj,uj,e⟩ := aid
  let m := w*(k 9+k 10)+j
  let l := w*(k 9+k 10-k 1)+j-1400*k 0
  have kn : 8 ≤ k 9+k 10 := by linarith [band.pos 9,band.floor]
  have ml : 8 ≤ m := by
    unfold m
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · linarith only [band.floor,mul_nonneg nw (show 0 ≤ k 9+k 10 by linarith)]
    linarith only [kn,nj]
  have mu : m ≤ 1660 := by
    unfold m
    linarith only [mul_le_mul_of_nonneg_left band.rev nw,uw,uj,band.cat]
  have lu : l ≤ m := by
    unfold l m
    linarith only [mul_nonneg nw (band.pos 1).le,band.pos 0]
  have ll : -132 ≤ l := by
    unfold l
    have q := mul_le_mul_of_nonneg_left (show 7 ≤ k 9+k 10-k 1 by linarith [band.b]) nw
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith [band.floor,band.a]
  have sq : l^2 ≤ 4*m*550 := by
    rcases le_total 0 l with h|h
    · linarith only [mul_le_mul_of_nonneg_left lu h,mul_le_mul_of_nonneg_right mu
        (show 0 ≤ m by linarith),mul_le_mul_of_nonneg_right lu (show 0 ≤ m by linarith),ml]
    linarith only [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr ll),ll,ml]
  have x := pair_bound (by linarith : 0 < m) sq H X
  have y := pair_bound (by norm_num : (0:ℝ) < 1/3)
    (show (k 1)^2 ≤ 4*(1/3)*(1/30) by linarith only [pow_le_pow_left₀ (band.pos 1).le band.b 2]) H Y
  have f : w/3 ≤ w-t := by rcases e with ⟨_,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  unfold l m at x
  linarith only [x,mul_le_mul_of_nonneg_left y nw,mul_le_mul_of_nonneg_right uw (sq_nonneg Y),
    mul_le_mul_of_nonneg_right f (sq_nonneg H),mul_nonneg (mul_nonneg nw (band.pos 0).le)
    (sq_nonneg H)]

#print axioms margin
end Wide
#print axioms Wide.petite
end
end GlobalEnvZ.Crossing.Net
