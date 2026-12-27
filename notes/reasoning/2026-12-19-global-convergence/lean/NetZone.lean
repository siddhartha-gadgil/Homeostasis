import NetSpare
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

def Covers (k : Nine.Rates) (E R : ℝ) (p : Species) :=
  ∃ (L : Lin) (e a d g w c : ℝ), 0 < e ∧ ∀ x ∈ pool E R, 5/8*R ≤ x 4 →
    work L e a d g w c (x-p) (velocity k 1 E R x) ≤ 0

theorem zone (band : Region k n) (hr : 0 < R) (ab : Supply k n E R) (hp : Growth.PositiveSteady k 1 E R p) :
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
  · obtain ⟨w,t,safe⟩ := petite band pu
    refine ⟨pick 5,1,1400,300*(1/k 2),(20+300*(k 3/k 2))*(1/k 4),w,10/3*n*(n/exitRate k),one_pos,?_⟩
    intro x hx _
    exact spare band (raw band hp hx) (mul_nonneg (band.pos 8).le (hx.1 6))
      pd.le ud (mul_nonneg (band.pos 5).le (hx.1 4)) ((mul_le_mul_of_nonneg_left (cap x hx) pn.le).trans (l u)) safe
  obtain ⟨β,γ,e,pb,pg,de,pr⟩ := profile band hr
  refine ⟨pick 5,(1/n)^2,5,β*(1/k 2),(γ+β*(k 3/k 2))*(1/k 4),1/25,10/3*unitCost k R,by positivity,?_⟩
  intro x hx r
  exact normal band (raw band hp hx) pu.le u (mul_nonneg (band.pos 8).le (hx.1 6))
    pd.le ud hr hx r pb pg de pr

end Wide
#print axioms Wide.zone
end
end GlobalEnvZ.Crossing.Net
