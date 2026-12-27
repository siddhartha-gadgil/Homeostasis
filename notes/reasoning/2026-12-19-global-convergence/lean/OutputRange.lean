import OutputExact
namespace GlobalEnvZ.Output
open Nine LeanTheory.CRN.Design
noncomputable section
variable {k : Nine.Rates} {m E R u v l : ℝ} {x : Species}

theorem feasible_down (hp : ∀ i, 0 < k i) (hm : 0 < m) (hu : 0 < u)
    (huv : u ≤ v) (hv : feasible k m E R v) : feasible k m E R u := by
  have ht := Regulator.time_pos hp hm
  have hi := hp 6
  have hb := hp 5
  have hj := hp 7
  have pd : 0 < floorC k m u := div_pos (mul_pos hm hu) hj
  have le : floorC k m u ≤ floorC k m v :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv hm.le) hj.le
  have h1 := hv.1
  refine ⟨by linarith,lt_of_le_of_lt ?_ hv.2⟩
  unfold cost load
  simp only [sub_self,mul_zero,add_zero]
  apply add_le_add (mul_le_mul_of_nonneg_left le (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div₀ (by have := pd.trans_le le; positivity)
    (mul_le_mul_of_nonneg_left le (by positivity)) (sub_pos.mpr h1) (by linarith)

def assay := Chemical.sample (1/100) 1

theorem targets (h : u ∈ Set.Icc (805/100 : ℝ) (945/100)) :
    ∃! l, ∃ x, Realizes assay (1/1000) 1 35 u l x ∧
      Chemical.Stable (tune assay l) (1/1000) 1 35 x := by
  have hp : ∀ i, 0 < assay i := (Chemical.sample_order (by norm_num : (0:ℝ) < 1/100) one_pos).pos
  have hm : (0:ℝ) < 1/1000 := by norm_num
  have he : 1 < u := by linarith [h.1]
  have hf : feasible assay (1/1000) 1 35 (945/100) := by
    norm_num [feasible,cost,floorC,load,Regulator.timeCost,assay,Chemical.sample]
  have hu := feasible_down hp hm (zero_lt_one.trans he) h.2 hf
  obtain ⟨l,⟨x,r⟩,un⟩ := (exact_test hp hm one_pos
    (by norm_num [assay,Chemical.sample]) he).mp hu
  refine ⟨l,⟨x,r,?_⟩,?_⟩
  · let k := Chemical.sample (1/100) l
    have hk : Regulator.Order k :=
      ⟨Chemical.sample_order (by norm_num) r.1,by norm_num [k,Chemical.sample]⟩
    have ha : Growth.PositiveSteady k (1/1000) 1 35 x := r.2.1
    have bound := Regulator.regulator_reserve hk.pos hm ha r.2.2.1
    have h1 : Regulator.demand k (1/1000) 1 < 26 := by
      norm_num [k,Chemical.sample,Regulator.demand,Regulator.timeCost]
    apply Regulator.rate_order hk hm.le one_pos (by norm_num) ha r.2.2.1
    rw [show Regulator.G k = 15/11 by
      norm_num [k,Chemical.sample,Regulator.G,Regulator.threshold,Regulator.delta,max_def],
      show k 5 = 1 by rfl]
    linarith
  · rintro a ⟨y,hy,_⟩
    exact un a ⟨y,hy⟩

theorem fractions (h : u ∈ Set.Icc (23/100 : ℝ) (27/100)) :
    ∃! l, ∃ x, Realizes assay (1/1000) 1 35 (35*u) l x ∧
      Chemical.Stable (tune assay l) (1/1000) 1 35 x :=
  targets ⟨by linarith [h.1],by linarith [h.2]⟩

#print axioms fractions
end
end GlobalEnvZ.Output
