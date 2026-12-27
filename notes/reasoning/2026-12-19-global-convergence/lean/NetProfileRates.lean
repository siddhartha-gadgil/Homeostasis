import NetProfile
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Profile

def adp (k : Nine.Rates) (m : ℝ) := k 0/(k 0+m)
def atp (k : Nine.Rates) (m : ℝ) := k 3/(k 3+k 4+m)

theorem rates (hk : ∀ i, 0 < k i) (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p) :
    delivery p (k 10/m) = k 7/m ∧ supply p (k 10/m) = k 4/m ∧
    adp k m ∈ Icc (0:ℝ) 1 ∧ atp k m ∈ Icc (0:ℝ) 1 := by
  have a := hp.2 3
  have c := hp.2 5
  have y := hp.2 6
  have h := hp.2 7
  norm_num [envz_field] at a c y h
  have p5 := hp.1 5
  have p2 := hp.1 2
  have v := add_pos (hk 0) hm
  have w := add_pos (add_pos (hk 3) (hk 4)) hm
  refine ⟨?_,?_,⟨(div_pos (hk 0) v).le,?_⟩,⟨(div_pos (hk 3) w).le,?_⟩⟩
  · unfold delivery
    field_simp
    linarith only [y,h]
  · unfold supply
    field_simp
    linarith only [a,c,y,h]
  · exact (div_le_iff₀ v).mpr (by linarith)
  exact (div_le_iff₀ w).mpr (by linarith [hk 4])

theorem adp_row (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (X Y H : ℝ) :
    (k 1*(Y-X)+k 0*(H-X)-m*X)/(k 0+m) =
      (p 0+(1-adp k m)*p 7)/p 1*(Y-X)+adp k m*H-X := by
  have a := hp.2 0
  have h := hp.2 7
  norm_num [envz_field] at a h
  have eq : k 1*p 1 = (k 0+m)*p 0 + m*p 7 := by linarith only [a,h]
  have w := add_pos (hk 0) hm
  have z := hp.1 1
  unfold adp
  field_simp
  linarith only [congrArg (fun v => v*(Y-X)) eq]

theorem atp_row (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) (X Y U C : ℝ) :
    (k 4+m)/(k 3+k 4+m)*(k 2*(X-Y)+k 3*(U-Y)+k 7*C-m*Y) =
    m*((k 4/m+1)*(p 2/p 1*(X-Y)+atp k m*(U-Y))+(1-atp k m)*(k 7/m*C-Y)) := by
  have q := hp.2 2
  norm_num [envz_field] at q
  have w := add_pos (add_pos (hk 3) (hk 4)) hm
  have z := hp.1 1
  unfold atp
  field_simp
  linarith only [congrArg (fun v => v*(k 4+m)*(X-Y)) q]

#print axioms rates
#print axioms adp_row
#print axioms atp_row
end Profile
end
end GlobalEnvZ.Crossing.Net
