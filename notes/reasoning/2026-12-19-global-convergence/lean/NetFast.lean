import NetDonorGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


namespace Fast
def rates (u v : ℝ) : Nine.Rates :=
  ![0.1,0.211,135.2+u,1,133.2+u,134.2/(368.8*v),1,132.2,24/13,1,10]
def state (v : ℝ) : Species := ![0.01,1,1,v,368.8,1,130,0.2]
def prices (u v : ℝ) (pv : 0 < v) : Prices (rates u v) (state v) := by
  refine ⟨132.2*368.8/134.2,1300/2.4,by norm_num,by norm_num,?_,by norm_num [rates,state]⟩
  norm_num [rates,state]
  field_simp
  ring
def weights : Weights := ⟨400000,500,500⟩

set_option maxHeartbeats 2400000 in
theorem endpoints {u y : ℝ} (hu : u = 0 ∨ u = 0.3) (hy : y = 0 ∨ y = 160) :
    DonorVertex (prices u 0.3 (by norm_num)) 1 weights 340 y := by
  apply donor_vertex
  rcases hu with rfl|rfl <;> rcases hy with rfl|rfl <;>
    norm_num [DonorCheck,Pivots,Prices.last,prices,rates,weights]

set_option maxHeartbeats 1600000 in
theorem interpolate {v y : ℝ} (pv : 0 < v) (hv : v ≤ 0.3) (hy : y = 0 ∨ y = 160) :
    DonorVertex (prices v v pv) 1 weights 340 y := by
  intro X Y U D H
  let f := fun (u w : ℝ) (hw : 0 < w) => donorLoss (prices u w hw) 1 weights 340 y X Y U D H
  have h : 0 ≤ (1-v/0.3)*f 0 0.3 (by norm_num)+(v/0.3)*f 0.3 0.3 (by norm_num) :=
    add_nonneg (mul_nonneg (by norm_num at hv ⊢; linarith) (endpoints (Or.inl rfl) hy X Y U D H))
      (mul_nonneg (by positivity) (endpoints (Or.inr rfl) hy X Y U D H))
  have eq : f v v pv = (1-v/0.3)*f 0 0.3 (by norm_num)+(v/0.3)*f 0.3 0.3 (by norm_num)+
      132.2*340*(1/v-1/0.3)*D^2 := by
    norm_num [f,donorLoss,Prices.last,prices,rates,weights]
    field_simp
    ring
  change 0 ≤ f v v pv
  rw [eq]
  exact add_nonneg h (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (one_div_le_one_div_of_le pv hv))) (sq_nonneg _))

end Fast
#print axioms Fast.interpolate
end
end GlobalEnvZ.Crossing.Net
