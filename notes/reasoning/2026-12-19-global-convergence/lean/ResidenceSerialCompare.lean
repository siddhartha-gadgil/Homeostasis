import ResidenceSerialTest
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

theorem serial_compare {d f j c : ℝ} (hd : 0 < d) (hj : 0 < j) (hc : 0 < c)
    (hf : j < f) :
    let q := 1/((d+f)/(d+c))-c/j
    q ≤ 0 ∨ travel q < d/f := by
  intro q
  by_cases hn : q ≤ 0
  · exact Or.inl hn
  right
  have hp := hj.trans hf
  have hq : q < d/(d+f) := by
    unfold q
    rw [one_div_div,add_div,add_sub_assoc]
    exact add_lt_of_neg_right _ (sub_neg.mpr (div_lt_div_of_pos_left hc hj (by linarith)))
  have aux : travel (d/(d+f)) < d/f := by
    unfold travel
    field_simp
    nlinarith only [hd,hp]
  apply lt_trans _ aux
  unfold travel
  have h := lt_of_not_ge hn
  linarith only [hq,mul_pos (sub_pos.mpr hq) (add_pos (h.trans hq) h)]

theorem serial_dominates {b c : Panel} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (id : Identified k m x (panel E R x) b c) :
    serialTest (panel E R x) b c (measuredRate (panel E R x) b c) := by
  have tx : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (equilibrium_totals hm x hx.2) 0
  let j := x 6+x 7+k 10/m*x 7
  let f := j+x 3+x 5
  let d := E-x 0-x 7-x 3-x 5
  have hd : 0 < d := by unfold d; linarith only [tx,hx.1 1,hx.1 2]
  have hj : 0 < j := add_pos (add_pos (hx.1 6) (hx.1 7)) (mul_pos (div_pos (hk 10) hm) (hx.1 7))
  have hf : j < f := by unfold f; linarith only [hx.1 3,hx.1 5]
  have e : measuredRate (panel E R x) b c = (d+f)/(d+x 5) := by
    rw [measuredRate,id.exit,id.adp,id.donor]
    simp only [Panel.load,panel,observe,Reading.free,add_sub_cancel_right,d,f,j]
    congr 1 <;> ring
  rw [serialTest,e,transferTime,panelTime,id.exit,id.adp,id.donor]
  exact (serial_compare hd hj (hx.1 5) hf).imp (fun h => h) (fun h => h.le)

#print axioms serial_compare
#print axioms serial_dominates
end
end GlobalEnvZ.Residence
