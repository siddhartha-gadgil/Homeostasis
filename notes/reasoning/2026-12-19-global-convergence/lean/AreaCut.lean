import AreaPeak
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

def pick (u : ℝ) : ℝ := if 0 < u then 1 else 0

theorem pick_mul (u : ℝ) : pick u * u = max u 0 := by
  unfold pick
  split
  · rename_i h; simp [max_eq_left h.le]
  · rename_i h; simp [max_eq_right (le_of_not_gt h)]

theorem pick_bound (u v : ℝ) : pick u * v ≤ max v 0 := by
  unfold pick
  split <;> simp

theorem edge {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) :
    (pick v - pick u) * (r*u) ≤ 0 := by
  have h : pick v*u ≤ pick u*u := by rw [pick_mul]; exact pick_bound _ _
  nlinarith only [mul_le_mul_of_nonneg_left h hr]

theorem force {r d M : ℝ} (hr : 0 ≤ r) (hd : |d| ≤ M) (u v : ℝ) :
    (pick v - pick u) * (r*d) ≤ r*M := by
  obtain ⟨a,b⟩ := abs_le.mp hd
  unfold pick
  split_ifs <;> nlinarith only [mul_le_mul_of_nonneg_left a hr,mul_le_mul_of_nonneg_left b hr]

abbrev Four := Fin 4 → ℝ
def massPlus (v : Four) := max (v 0) 0 + max (v 1) 0 + max (v 2) 0 + max (v 3) 0
def cut (u v : Four) := pick (u 0)*v 0 + pick (u 1)*v 1 + pick (u 2)*v 2 + pick (u 3)*v 3

theorem cut_self (u : Four) : cut u u = massPlus u := by simp [cut,massPlus,pick_mul]

theorem cut_le (u v : Four) : cut u v ≤ massPlus v :=
  add_le_add (add_le_add (add_le_add (pick_bound _ _) (pick_bound _ _))
    (pick_bound _ _)) (pick_bound _ _)

theorem massPlus_bound {v : Four} (h : v 0 + v 1 + v 2 + v 3 = 0) (i : Fin 4) :
    |v i| ≤ massPlus v := by
  have a (j : Fin 4) := le_max_left (v j) 0
  have b (j : Fin 4) := le_max_right (v j) 0
  unfold massPlus
  fin_cases i <;> norm_num <;> apply abs_le.mpr <;> constructor <;>
    linarith [a 0,a 1,a 2,a 3,b 0,b 1,b 2,b 3]

theorem Support.cut_peak (h : Support k m E R S) (f g : Species → Four)
    (hf : Continuous f) (hd : ∀ (z : ℝ → Species) (v : Species), HasDerivAt z v 0 →
      HasDerivAt (fun t => f (z t)) (g v) 0)
    (zero : ∀ x ∈ S, f x 0 + f x 1 + f x 2 + f x 3 = 0) :
    ∃ x ∈ S, (∀ y ∈ S, ∀ i, |f y i| ≤ massPlus (f x)) ∧
      cut (f x) (g (velocity k m E R x)) = 0 := by
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMaxOn h.ne
    (show Continuous (fun y => massPlus (f y)) by unfold massPlus; fun_prop).continuousOn
  refine ⟨x,hx,fun y hy i => (massPlus_bound (zero y hy) i).trans (hm hy),?_⟩
  obtain ⟨z,hz,dz,hs⟩ := h.curve x hx
  have peak : IsLocalMax (fun t => cut (f x) (f (z t))) 0 := by
    filter_upwards [hs] with t ht
    change cut _ _ ≤ cut _ (f (z 0))
    rw [hz,cut_self]
    exact (cut_le _ _).trans (hm ht)
  have d := hasDerivAt_pi.mp (hd _ _ dz)
  exact peak.hasDerivAt_eq_zero (((((d 0).const_mul _).add ((d 1).const_mul _)).add
    ((d 2).const_mul _)).add ((d 3).const_mul _))

end
end GlobalEnvZ.Area
