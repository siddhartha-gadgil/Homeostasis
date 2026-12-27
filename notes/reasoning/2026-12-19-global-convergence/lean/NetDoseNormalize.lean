import NetDoseTotals
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Dose
open Coupled Coupled.Wide Profile Cube

def shape (L : ℝ) (v : Species) : Species :=
  ![1+v 0,2*(1+v 1),5*(1+v 2),10*(1+v 3),
    597+(600-3/L)*v 4-(3-3/L)*v 5,3*(1+v 5),
    199+(200-1/L)*v 6-(1-1/L)*v 7,1+v 7]

theorem identify {L B : ℝ} (hl : 1 ≤ L) (hp : ∀ j, 0 < ref s L B j) (x : Species) :
    let v := delta (ref s L B) x
    s • Partition.stretch (shape L v) L (B*(1+v 3)) = x := by
  intro v
  have pl : 0 < L := by linarith
  ext j
  apply Eq.trans _ (recover hp x j)
  change _ = ref s L B j*(1+v j)
  fin_cases j <;> simp [Partition.stretch,shape,ref] <;> field_simp <;> ring

theorem distance {L e : ℝ} {v : Species} (hl : 1 ≤ L) (he : 0 ≤ e)
    (h : ∀ j, |v j| ≤ 30*e) : dist (shape L v) sample ≤ 18100*e := by
  have t : 0 < L := by linarith
  have a := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hl)
  have f3 : 0 < 3/L := by positivity
  have c : 0 ≤ 3-3/L := sub_nonneg.mpr ((div_le_iff₀ t).mpr (by linarith))
  have d : 0 ≤ 1-1/L := by linarith
  have f : 0 < 1/L := by positivity
  have g : 0 ≤ 600-3/L := by linarith
  have j : 0 ≤ 200-1/L := by linarith
  have u (r : ℝ) (hr : 0 ≤ r) (i : Fin 8) := mul_le_mul_of_nonneg_left (h i) hr
  have aux (r w : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w) (h' : r+w ≤ 603) (i j : Fin 8) :
      |r*v i-w*v j| ≤ 18100*e := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hw]
    linarith only [he,u r hr i,u w hw j,mul_le_mul_of_nonneg_right h' he]
  apply (dist_pi_le_iff (by positivity : 0 ≤ 18100*e)).mpr
  intro i
  fin_cases i <;> simp [Real.dist_eq,shape,sample,-one_div] <;> apply abs_le.mpr <;> constructor <;>
    linarith only [he,abs_le.mp (h 0),abs_le.mp (h 1),abs_le.mp (h 2),
      abs_le.mp (h 3),abs_le.mp (h 5),abs_le.mp (h 7),
      abs_le.mp (aux _ _ g c (by linarith) 4 5),
      abs_le.mp (aux _ _ j d (by linarith) 6 7)]

#print axioms identify
#print axioms distance
end Dose
end
end GlobalEnvZ.Crossing.Net
