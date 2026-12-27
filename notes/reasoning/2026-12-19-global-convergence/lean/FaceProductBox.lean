import FaceBox
import FaceProduct
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

theorem product (hl : L ∈ Icc (3/4:ℝ) 1)
    (hj : J ∈ Icc (0:ℝ) (3/100)) (hg : G ∈ Icc (0:ℝ) (1:ℝ)) :
    Nonempty (Core L J G) := by
  obtain ⟨l0,l1⟩ := hl
  obtain ⟨j0,j1⟩ := hj
  obtain ⟨g0,g1⟩ := hg
  have hb := full Product.frame (4*(1-L)) (by change 74 ≤ 103; norm_num)
    (by change 0 < 74; norm_num) Product.axes Product.same
  refine ⟨box 400 (.inl rfl) Product.frame 0 12 0 400 300 hb ?_ ?_ ?_ ?_
    (Product.complete 0 (by norm_num))
    (Product.complete 1 (by norm_num))
    (Product.complete 2 (by norm_num))
    (Product.complete 3 (by norm_num))
    (Product.complete 4 (by norm_num))
    (Product.complete 5 (by norm_num))
    (Product.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring
  · constructor <;> push_cast <;> linarith
  · constructor <;> push_cast <;> linarith

#print axioms product
end
end GlobalEnvZ.Priced.Face
