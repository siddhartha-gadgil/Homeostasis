import FaceTiles
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section

def axisOK (d : Data) (i : ℕ) : Bool :=
  i < d.n && (List.range d.n).all (fun j =>
    d.price false j == 1 && d.price true j == 1 && |d.v j 5| ≤ d.v i 5) &&
  (List.range 5).all fun j => d.v i ⟨j%6,by omega⟩ == 0

theorem axis_safe (d : Data) (s : ℝ) {i : ℕ} (h : axisOK d i = true) :
    Safe (d.ball s) (-clear : X → X) := by
  simp only [axisOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨hi,bound⟩,zeros⟩ := h
  have u (j : ℕ) (hj : j < d.n) : d.point s j = lift (d.v j) := by
    simp [Data.point,Data.cost,mix,(bound j hj).1.1,(bound j hj).1.2]
  let T := ContinuousLinearMap.id ℝ X - clear
  have keep : d.ball s ⊆ T ⁻¹' d.ball s := by
    have v (j : ℕ) (hj : j < d.n) : T (d.point s j) ∈ d.ball s := by
      have hi' := d.vertex_mem s hi
      rw [u i hi] at hi'
      have h5 (k : Fin 6) (hk : k ≠ 5) : d.v i k = 0 := by
        fin_cases k <;> first | contradiction | exact zeros 0 (by norm_num) |
          exact zeros 1 (by norm_num) | exact zeros 2 (by norm_num) |
          exact zeros 3 (by norm_num) | exact zeros 4 (by norm_num)
      have lim : |(d.v j 5:ℝ)| ≤ d.v i 5 := by exact_mod_cast (bound j hj).2
      have ht : (d.v j 5:ℝ) ∈ segment ℝ (-(d.v i 5:ℝ)) (d.v i 5) := by
        rw [segment_eq_Icc (by linarith [abs_nonneg (d.v j 5:ℝ)])]
        exact abs_le.mp lim
      obtain ⟨a,b,ha,hb,hab,e⟩ := ht
      convert d.convex s (d.neg_mem s hi') hi' ha hb hab using 1
      rw [u j hj]
      change lift (d.v j) - vec (lift (d.v j) 0) (lift (d.v j) 1) (lift (d.v j) 2)
        (lift (d.v j) 3) (lift (d.v j) 4) 0 = _
      ext k
      fin_cases k <;> simp [vec,lift,h5]
      simpa using e.symm
    apply convexHull_min
    · intro x hx
      rcases hx with ⟨j,rfl⟩|hx
      · exact v j j.isLt
      have hneg : T (-x) ∈ d.ball s := by
        obtain ⟨j,he⟩ := (show -x ∈ d.corners s from hx)
        rw [← he]
        exact v j j.isLt
      simpa using d.neg_mem s hneg
    · exact (d.convex s).linear_preimage T.toLinearMap
  exact ⟨1,one_pos,fun x hx => by simpa [T,sub_eq_add_neg] using
    (show T x ∈ d.ball s from keep hx)⟩

theorem first_axis : axisOK Tile1.cert.data 178 = true := by kernel_fact
theorem fourth_axis : axisOK Tile4.cert.data 340 = true := by kernel_fact
theorem fifth_axis : axisOK Tile5.cert.data 292 = true := by kernel_fact

#print axioms axis_safe
#print axioms first_axis
#print axioms fourth_axis
#print axioms fifth_axis
end
end GlobalEnvZ.Priced.Face
