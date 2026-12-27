import FaceUnion
import FaceBand1
import FaceBand3
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

theorem band1 : Region 100 200 700 800 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  have hb := full Band1.frame ((800-800*L)/100) (by change 1375 ≤ 1404; norm_num)
    (by change 0 < 1375; norm_num) Band1.axes Band1.same
  refine ⟨prism Band1.frame 100 200 700 hb ?_ ?_ hj hg
    (Band1.complete 0 (by norm_num))
    (Band1.complete 1 (by norm_num))
    (Band1.complete 2 (by norm_num))
    (Band1.complete 3 (by norm_num))
    (Band1.complete 4 (by norm_num))
    (Band1.complete 5 (by norm_num))
    (Band1.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem band3 : Region 50 100 700 800 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  have hb := full Band3.frame ((800-800*L)/100) (by change 1125 ≤ 1154; norm_num)
    (by change 0 < 1125; norm_num) Band3.axes Band3.same
  refine ⟨prism Band3.frame 50 100 700 hb ?_ ?_ hj hg
    (Band3.complete 0 (by norm_num))
    (Band3.complete 1 (by norm_num))
    (Band3.complete 2 (by norm_num))
    (Band3.complete 3 (by norm_num))
    (Band3.complete 4 (by norm_num))
    (Band3.complete 5 (by norm_num))
    (Band3.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

end
end GlobalEnvZ.Priced.Face
