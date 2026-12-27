import NetPetite
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}
variable {z v : Species}

theorem exposed (band : Region k n) {w j t s : ℝ}
    (aid : Aid k w j t) (ls : -1 ≤ s) (us : s ≤ 1) (P C X H : ℝ) :
    s*P*C-k 10*P*X+(k 10-j)*P*H ≤ 7/8*P^2+1/2*C^2+200*X^2+t*H^2 := by
  obtain ⟨_,_,nj,uj,e⟩ := aid
  have c := (mixed ls us P C X).1
  have h : (k 10-j)*P*H ≤ 1/4*P^2+t*H^2 := by
    rcases e with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · linarith only [sq_nonneg P]
    apply pair_bound (by norm_num)
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr uj) (by linarith [band.cat] : k 10-j ≤ 10) 2]
  have x := pair_bound (s := -(k 10)) (t := 200) (by norm_num : (0:ℝ) < 1/8)
    (by linarith only [pow_le_pow_left₀ (band.pos 10).le band.cat 2]) P X
  linarith only [x,h,c]

theorem spare (band : Region k n) (row : System k n x p z v) (ns : 0 ≤ k 8*x 6)
    (pd : 0 ≤ k 5*p 3) (ud : n*(k 5*p 3) ≤ 3/5*exitRate k)
    (lg : 0 ≤ k 5*x 4) (ug : n*(k 5*x 4) ≤ 2*exitRate k)
    {w t : ℝ} (safe : Aid k w (w*(k 8*p 0)) t) :
    work (pick 5) 1 1400 (300*(1/k 2)) ((180+300*(k 3/k 2))*(1/k 4)) w (10/3*n*(n/exitRate k)) z v ≤ 0 := by
  have d := residual band row 300 180 0 (by norm_num) (by norm_num) (by simp)
  have pn : 0 < n := by linarith [band.big]
  have pe : 0 < exitRate k := by unfold exitRate; have := band.pos 6; have := band.pos 7; positivity
  let r := n/exitRate k
  have pr : 0 < r := div_pos pn pe
  have qp : r*(k 5*p 3) ≤ 3/5 := by unfold r; rwa [div_mul_eq_mul_div,div_le_iff₀ pe]
  have gp : r*(k 5*x 4) ≤ 2 := by unfold r; rwa [div_mul_eq_mul_div,div_le_iff₀ pe]
  have h := exposed band safe (s := 1-10/3*(r*(k 5*p 3)))
    (by linarith only [qp]) (by linarith only [mul_nonneg pr.le pd])
    (V z) (n*z 5) (X z) (z 0)
  have q := margin band safe (X z) (Y z) (z 0)
  have xy := lateral band (X z) (Y z)
  obtain ⟨lc,lj,uc,lf,uf⟩ := fraction band
  have yh : 300*(n/k 2)*Y z*z 5 ≤ 1/2*(n*z 5)^2+70*(Y z)^2 := by
    let a := 300*(n/k 2)
    have pa : 0 ≤ a := by unfold a; positivity
    have ua : a ≤ 35/3*n := by unfold a; linarith [band.big]
    linarith only [sq_nonneg (a*z 5-140*Y z),sq_nonneg (n*z 5),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pa ua 2) (sq_nonneg (z 5))]
  let b := 180*(n/k 4)+300*delay k n-10/3*n*(r*(k 5*x 4))
  have bl : -27*n ≤ b := by
    unfold b
    linarith only [lf,lj,pn,mul_le_mul_of_nonneg_left gp pn.le]
  have bu : b ≤ 27*n := by
    unfold b
    linarith only [uf,uc,lc,band.big,mul_nonneg pn.le (mul_nonneg pr.le lg)]
  have uh : b*U z*z 5 ≤ 23/10*(n*z 5)^2+80*(U z)^2 := by
    linarith only [sq_nonneg (b*z 5-160*U z),sq_nonneg (n*z 5),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr bu) (sub_nonneg.mpr bl)) (sq_nonneg (z 5))]
  unfold b at uh
  have cc := capture band row pd (mul_pos pn pr).le
  have e : r*exitRate k = n := div_mul_cancel₀ _ pe.ne'
  unfold work
  change _+10/3*n*r*(z 5*v 5)+_+_+_+_+_ ≤ 0
  rw [row.pool,row.sensor,row.adp]
  linarith only [q,h,yh,uh,d,sq_nonneg (n*z 5),cc,xy,mul_nonneg (mul_nonneg (mul_pos pn pr).le lg) (sq_nonneg (z 5)),
    mul_nonneg (mul_nonneg safe.1 ns) (sq_nonneg (z 0)),
    congrArg (fun b => b*(n*(z 5)^2)) e,sq_nonneg (X z),sq_nonneg (U z),sq_nonneg (Y z),
    sq_nonneg (12*Y z-52*X z),sq_nonneg (9*Y z-10*U z)]

end Wide
#print axioms Wide.spare
end
end GlobalEnvZ.Crossing.Net
