import NetSpare
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory Both
variable {n : ℝ}

def Covers (k : Nine.Rates) (E R : ℝ) (p : Species) :=
  ∃ (L : Lin) (e a d g w c : ℝ), 0 < e ∧ ∀ x ∈ pool E R, 5/8*R ≤ x 4 →
    work L e a d g w c (x-p) (velocity k 1 E R x) ≤ 0

theorem zone (band : Band k n) (ab : n*E ≤ R) (hp : Growth.PositiveSteady k 1 E R p) :
    Covers k E R p := by
  obtain ⟨ud,l⟩ := ratio band ab hp
  have pn : 0 < n := by linarith [band.big]
  have pu := mul_pos (band.pos 8) (hp.1 0)
  have pd := mul_pos (band.pos 5) (hp.1 3)
  have cap (x : Species) (hx : x ∈ pool E R) : k 5*x 4 ≤ k 5*R := by
    apply mul_le_mul_of_nonneg_left _ (band.pos 5).le
    have nn : ∀ i, 0 ≤ x i := hx.1
    have r : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
    linarith only [r,nn 5,nn 6,nn 7]
  rcases le_total 8 (n*(k 8*p 0)) with u|u
  · obtain ⟨w,t,nw,safe,f⟩ := petite pu
    refine ⟨pick 5,1,1400,500*(1/n),500*(1/n),w,2*n,one_pos,?_⟩
    intro x hx _
    exact spare band (raw band hp hx) (mul_nonneg (band.pos 8).le (hx.1 6))
      pd.le ud (mul_nonneg (band.pos 5).le (hx.1 4)) ((cap x hx).trans (l u)) nw safe (f ..)
  rcases le_total (k 5*R) (3*n) with g|g
  · refine ⟨pick 5,(1/n)^2,8,2*(1/n),3/2*(1/n),1/25,3*(1/n),by positivity,?_⟩
    intro x hx _
    apply moderate band (raw band hp hx) pu.le u (mul_nonneg (band.pos 8).le (hx.1 6))
      pd.le ud (mul_nonneg (one_div_pos.mpr pn).le (mul_nonneg (band.pos 5).le (hx.1 4)))
    rw [div_mul_eq_mul_div,div_le_iff₀ pn,one_mul]
    exact (cap x hx).trans g
  refine ⟨total+pick 5,(1/n)^2,14,3*(1/n),3*(1/n),1/25,3*(1/n),by positivity,?_⟩
  intro x hx r
  apply normal band (raw band hp hx) pu.le u (mul_nonneg (band.pos 8).le (hx.1 6))
    pd.le ud
  rw [div_mul_eq_mul_div,le_div_iff₀ pn]
  linarith only [g,mul_le_mul_of_nonneg_left r (band.pos 5).le]

end Wide
#print axioms Wide.zone
end
end GlobalEnvZ.Crossing.Net
