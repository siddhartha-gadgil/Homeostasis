import NetDoseCompare
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

def ref (s L B : ℝ) : Species :=
  ![s,2*s,5*s,B*s,(600*L-3)*s,3*s,(200*L-1)*s,s]

def nearby (e E R E' R' : ℝ) := |E'-E| ≤ E*e ∧ |R'-R| ≤ R*e

theorem amounts {L B : ℝ} (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R (ref s L B)) :
    E = s*(B+12) ∧ R = s*(800*L) := by
  have q := Critical.equilibrium_totals hm _ hp.2
  have a := congrFun q 0
  have b := congrFun q 1
  simp [envzCons,ref] at a b
  constructor <;> linarith

theorem limits {L B e E' R' : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R (ref s L B))
    (hx : Growth.PositiveSteady k m E' R' x) (h : nearby e E R E' R')
    (v : Species) (eq : ∀ j, ref s L B j*(1+v j) = x j) (ht : v 1 = v 2) :
    Fits B L e (v 0) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  obtain ⟨a,b⟩ := amounts hm hp
  have q := Critical.equilibrium_totals hm _ hx.2
  have u := congrFun q 0
  have w := congrFun q 1
  simp [envzCons] at u w
  simp [ref] at eq
  have ae : E'-E = s*(v 0+7*v 2+B*v 3+3*v 5+v 7) := by
    rw [← u,a,← eq 0,← eq 1,← eq 2,← eq 3,← eq 5,← eq 7,ht]
    simp
    ring
  have ar : R'-R = s*((600*L-3)*v 4+3*v 5+(200*L-1)*v 6+v 7) := by
    rw [← w,b,← eq 4,← eq 5,← eq 6,← eq 7]
    simp
    ring
  obtain ⟨i,j⟩ := h
  rw [ae,a,abs_mul,abs_of_pos hs,mul_assoc] at i
  rw [ar,b,abs_mul,abs_of_pos hs,mul_assoc] at j
  exact ⟨le_of_mul_le_mul_left i hs,le_of_mul_le_mul_left j hs⟩

theorem sensitivity {L B e E' R' : ℝ} (hs : 0 < s) (hl : 1 ≤ L) (hb : 10 ≤ B)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 ≤ e) (le : e ≤ 1/10)
    (hp : Growth.PositiveSteady k m E R (ref s L B))
    (hx : Growth.PositiveSteady k m E' R' x) (h : nearby e E R E' R') :
    ∀ j, |x j / ref s L B j-1| ≤ 30*e := by
  let v := delta (ref s L B) x
  obtain ⟨ht,ord⟩ := compare hk hm hp hx (le_refl _)
  obtain ⟨a,t,w,u,c,y,g⟩ := bound hb hl he le (limits hs hm hp hx h v (recover hp.1 x) ht) ord
  intro j
  change Close (30*e) (delta (ref s L B) x j)
  fin_cases j
  · exact a
  · exact ht.symm ▸ (show Close (30*e) (delta (ref s L B) x 2) from t)
  · exact t
  · exact w
  · exact u
  · exact c
  · exact y
  · exact g

#print axioms sensitivity
end Dose
end
end GlobalEnvZ.Crossing.Net
