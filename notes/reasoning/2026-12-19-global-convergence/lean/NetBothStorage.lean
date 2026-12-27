import NetDissipation
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
variable {b k : ℝ}
local notation "K" => rates b k
local notation "SteadyAt" => Growth.PositiveSteady K 1 3.2 500 p

def Covered (b k : ℝ) (p : Species) :=
  ∃ (L : Lin) (a d g w c : ℝ), ∀ x ∈ pool 3.2 500, 340 ≤ x 4 →
    power L a d g w c (x-p) (velocity (rates b k) 1 3.2 500 x) ≤ 0

theorem storage (hb : 0 < b) (hk : 0 < k) (hp : SteadyAt) : Covered b k p := by
  obtain ⟨ud,small,mid,_⟩ := limits hb hp
  have ld := mul_pos hb (hp.1 3)
  have pu := mul_pos hk (hp.1 0)
  have cap (x : Species) (hx : x ∈ pool 3.2 500) : x 4 ≤ 500 := by
    have nn : ∀ i, 0 ≤ x i := hx.1
    have r : x 4+x 5+x 6+x 7 = 500 := congrFun hx.2 1
    linarith only [r,nn 5,nn 6,nn 7]
  rcases le_total (1/20) (k*p 0) with h|h
  · let w := 10/(k*p 0)
    have nw : 0 ≤ w := by unfold w; positivity
    have uw : w ≤ 200 := (div_le_iff₀ pu).mpr (by linarith)
    have e : w*(k*p 0) = 10 := div_mul_cancel₀ _ pu.ne'
    refine ⟨pick 5,1000,4,4,w,200,?_⟩
    intro x hx _
    have u := (mul_le_mul_of_nonneg_left (cap x hx) hb.le).trans (small h)
    apply complex_loss (kinetics hp hx) (mul_nonneg hk.le (hx.1 6)) ld.le ud nw
      (t := 0) (Or.inl ⟨e,rfl⟩)
    rw [e]
    exact tiny nw uw (mul_nonneg hb.le (hx.1 4)) u _ _ _ _ _
  rcases le_total b (3/5) with l|l
  · refine ⟨pick 5,18000,90,75,100,200,?_⟩
    intro x hx _
    have u : b*x 4 ≤ 300 := by linarith only [mul_le_mul_of_nonneg_left (cap x hx) hb.le,l]
    apply complex_loss (kinetics hp hx) (mul_nonneg hk.le (hx.1 6)) ld.le ud (by norm_num)
      (t := 100) (Or.inr ⟨by linarith,by linarith,rfl⟩)
    exact middle (by linarith) (by linarith) (mul_nonneg hb.le (hx.1 4)) u _ _ _ _ _
  obtain ⟨a,d,_⟩ := mid l
  refine ⟨total+pick 5,180000,440,460,300,130/(b*p 3),?_⟩
  intro x hx r
  apply dissipation (kinetics hp hx) (mul_nonneg hk.le (hx.1 6))
    ((le_div_iff₀ ld).mpr a) ((div_le_iff₀ ld).mpr d) (div_mul_cancel₀ _ ld.ne') _ pu.le h
  linarith only [mul_le_mul_of_nonneg_left r hb.le,l]

end Both
#print axioms Both.storage
end
end GlobalEnvZ.Crossing.Net
