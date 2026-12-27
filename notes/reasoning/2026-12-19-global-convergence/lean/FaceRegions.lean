import TileBox
import FaceFar
import FaceUpper
import FaceLower
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

theorem upper (hl : L ∈ Icc (0:ℝ) 1)
    (hj : J ∈ Icc (3/8:ℝ) 1) (hg : G ∈ Icc (3/8:ℝ) (1:ℝ)) :
    Nonempty (Core L J G) := by
  obtain ⟨l0,l1⟩ := hl
  obtain ⟨j0,j1⟩ := hj
  obtain ⟨g0,g1⟩ := hg
  have hb := full Upper.frame (1-L) (by change 341 ≤ 370; norm_num)
    (by change 0 < 341; norm_num) Upper.axes Upper.same
  refine ⟨box 800 (.inr rfl) Upper.frame 300 800 300 800 0 hb ?_ ?_ ?_ ?_
    (Upper.complete 0 (by norm_num))
    (Upper.complete 1 (by norm_num))
    (Upper.complete 2 (by norm_num))
    (Upper.complete 3 (by norm_num))
    (Upper.complete 4 (by norm_num))
    (Upper.complete 5 (by norm_num))
    (Upper.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring
  · constructor <;> push_cast <;> linarith
  · constructor <;> push_cast <;> linarith

theorem lower (hl : L ∈ Icc (0:ℝ) 1)
    (hj : J ∈ Icc (1/4:ℝ) 1) (hg : G ∈ Icc (1/4:ℝ) (3/8:ℝ)) :
    Nonempty (Core L J G) := by
  obtain ⟨l0,l1⟩ := hl
  obtain ⟨j0,j1⟩ := hj
  obtain ⟨g0,g1⟩ := hg
  have hb := full Lower.frame (1-L) (by change 428 ≤ 457; norm_num)
    (by change 0 < 428; norm_num) Lower.axes Lower.same
  refine ⟨box 800 (.inr rfl) Lower.frame 200 800 200 300 0 hb ?_ ?_ ?_ ?_
    (Lower.complete 0 (by norm_num))
    (Lower.complete 1 (by norm_num))
    (Lower.complete 2 (by norm_num))
    (Lower.complete 3 (by norm_num))
    (Lower.complete 4 (by norm_num))
    (Lower.complete 5 (by norm_num))
    (Lower.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring
  · constructor <;> push_cast <;> linarith
  · constructor <;> push_cast <;> linarith

theorem far (hl : L ∈ Icc (0:ℝ) (7/8))
    (hj : J ∈ Icc (1/4:ℝ) 1) (hg : G ∈ Icc (0:ℝ) (1/4)) :
    Nonempty (Core L J G) := by
  obtain ⟨l0,l1⟩ := hl
  obtain ⟨j0,j1⟩ := hj
  obtain ⟨g0,g1⟩ := hg
  refine ⟨tileBox (s := 8*L/7) Far.cert 200 800 0 200 0 700 ?_ ?_ ?_ ?_
    (Far.complete 0 (by norm_num))
    (Far.complete 1 (by norm_num))
    (Far.complete 2 (by norm_num))
    (Far.complete 3 (by norm_num))
    (Far.complete 4 (by norm_num))
    (Far.complete 5 (by norm_num))
    (Far.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring
  · constructor <;> push_cast <;> linarith
  · constructor <;> push_cast <;> linarith

#print axioms upper
#print axioms lower
#print axioms far
end
end GlobalEnvZ.Priced.Face
