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

theorem coupling {j b : ℝ} (pn : 0 < n) (lj : 0 ≤ j) (uj : j ≤ 7/6)
    (bl : -10*n ≤ b) (bu : b ≤ (20/3+10*j)*n) (U C : ℝ) :
    b*U*C ≤ 23/10*(n*C)^2+(11+23*j)*U^2 := by
  have bs : b^2 ≤ (46/5)*(11+23*j)*n^2 := by
    rcases le_total b 0 with h|h
    · linarith only [pow_le_pow_left₀ (neg_nonneg.mpr h) (show -b ≤ 10*n by linarith) 2,
        mul_nonneg lj (sq_nonneg n),sq_nonneg n]
    linarith only [pow_le_pow_left₀ h bu 2,
      mul_nonneg (mul_nonneg lj (sub_nonneg.mpr uj)) (sq_nonneg n),
      mul_nonneg (sub_nonneg.mpr uj) (sq_nonneg n),sq_nonneg n]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pn)
  linarith only [mul_le_mul_of_nonneg_right bs (sq_nonneg U),sq_nonneg (b*U-23/5*n^2*C)]

theorem spare (band : Region k n) (row : System k n x p z v) (ns : 0 ≤ k 8*x 6)
    (pd : 0 ≤ k 5*p 3) (ud : n*(k 5*p 3) ≤ 3/5*exitRate k)
    (lg : 0 ≤ k 5*x 4) (ug : n*(k 5*x 4) ≤ 3*exitRate k)
    {w t : ℝ} (safe : Aid k w (w*(k 8*p 0)) t) :
    work (pick 5) 1 1400 (300*(1/k 2)) ((20+300*(k 3/k 2))*(1/k 4)) w (10/3*n*(n/exitRate k)) z v ≤ 0 := by
  have pc := band.pos 2
  have pd3 := band.pos 3
  obtain ⟨lc,lj,uc,lf,uf⟩ := fraction band
  have d := residual band row 300 20 30 (by norm_num) (by positivity) (by linarith)
  have pn : 0 < n := by linarith [band.big]
  have pe : 0 < exitRate k := by unfold exitRate; have := band.pos 6; have := band.pos 7; positivity
  let r := n/exitRate k
  have pr : 0 < r := div_pos pn pe
  have qp : r*(k 5*p 3) ≤ 3/5 := by unfold r; rwa [div_mul_eq_mul_div,div_le_iff₀ pe]
  have gp : r*(k 5*x 4) ≤ 3 := by unfold r; rwa [div_mul_eq_mul_div,div_le_iff₀ pe]
  have h := exposed band safe (s := 1-10/3*(r*(k 5*p 3)))
    (by linarith only [qp]) (by linarith only [mul_nonneg pr.le pd])
    (V z) (n*z 5) (X z) (z 0)
  have q := margin band safe (X z) (Y z) (z 0)
  have xy := lateral band (X z) (Y z)
  have uj : delay k n ≤ 7/6 := by linarith
  have yh : 300*(n/k 2)*Y z*z 5 ≤ 1/2*(n*z 5)^2+70*(Y z)^2 := by
    let a := 300*(n/k 2)
    have pa : 0 ≤ a := by unfold a; positivity
    have ua : a ≤ 35/3*n := by unfold a; linarith [band.big]
    linarith only [sq_nonneg (a*z 5-140*Y z),sq_nonneg (n*z 5),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pa ua 2) (sq_nonneg (z 5))]
  let b := 20*(n/k 4)+300*delay k n-10/3*n*(r*(k 5*x 4))
  have bl : -10*n ≤ b := by
    unfold b
    linarith only [lf,lj,pn,mul_le_mul_of_nonneg_left gp pn.le]
  have bu : b ≤ (20/3+10*delay k n)*n := by
    unfold b
    linarith only [uf,band.big,mul_le_mul_of_nonneg_right band.big lj,mul_nonneg pn.le (mul_nonneg pr.le lg)]
  have uh := coupling pn lj uj bl bu (U z) (z 5)
  unfold b at uh
  have cc := capture band row pd (mul_pos pn pr).le
  have e : r*exitRate k = n := div_mul_cancel₀ _ pe.ne'
  unfold work
  change _+10/3*n*r*(z 5*v 5)+_+_+_+_+_ ≤ 0
  rw [row.pool,row.sensor,row.adp]
  linarith only [q,h,yh,uh,d,sq_nonneg (n*z 5),cc,xy,mul_nonneg (mul_nonneg (mul_pos pn pr).le lg) (sq_nonneg (z 5)),
    mul_nonneg (mul_nonneg safe.1 ns) (sq_nonneg (z 0)),
    congrArg (fun b => b*(n*(z 5)^2)) e,sq_nonneg (X z),sq_nonneg (U z),sq_nonneg (Y z),
    sq_nonneg (12*Y z-52*X z),sq_nonneg (5*Y z-2*U z),
    mul_nonneg lj (sq_nonneg (3*Y z-U z)),
    mul_le_mul_of_nonneg_right uj (sq_nonneg (U z)),mul_le_mul_of_nonneg_right uj (sq_nonneg (Y z))]

end Wide
#print axioms Wide.coupling
#print axioms Wide.spare
end
end GlobalEnvZ.Crossing.Net
