import FaceUnion
import FaceTile1
import FaceTile2
import FaceTile3
import FaceTile4
import FaceTile5
import FaceTile6
import FaceTile7
import FaceBand2
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}

theorem tile1 : Region 16 50 0 200 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  refine ⟨tilePrism (s := (800*L-0)/200) Tile1.cert 16 50 0 200 ?_ ?_ hj hg
    (Tile1.complete 0 (by norm_num))
    (Tile1.complete 1 (by norm_num))
    (Tile1.complete 2 (by norm_num))
    (Tile1.complete 3 (by norm_num))
    (Tile1.complete 4 (by norm_num))
    (Tile1.complete 5 (by norm_num))
    (Tile1.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem tile2 : Region 50 200 0 200 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  refine ⟨tilePrism (s := (800*L-0)/200) Tile2.cert 50 200 0 200 ?_ ?_ hj hg
    (Tile2.complete 0 (by norm_num))
    (Tile2.complete 1 (by norm_num))
    (Tile2.complete 2 (by norm_num))
    (Tile2.complete 3 (by norm_num))
    (Tile2.complete 4 (by norm_num))
    (Tile2.complete 5 (by norm_num))
    (Tile2.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem tile3 : Region 50 200 200 600 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  refine ⟨tilePrism (s := (800*L-200)/400) Tile3.cert 50 200 200 600 ?_ ?_ hj hg
    (Tile3.complete 0 (by norm_num))
    (Tile3.complete 1 (by norm_num))
    (Tile3.complete 2 (by norm_num))
    (Tile3.complete 3 (by norm_num))
    (Tile3.complete 4 (by norm_num))
    (Tile3.complete 5 (by norm_num))
    (Tile3.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem tile4 : Region 16 50 200 600 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  refine ⟨tilePrism (s := (800*L-200)/400) Tile4.cert 16 50 200 600 ?_ ?_ hj hg
    (Tile4.complete 0 (by norm_num))
    (Tile4.complete 1 (by norm_num))
    (Tile4.complete 2 (by norm_num))
    (Tile4.complete 3 (by norm_num))
    (Tile4.complete 4 (by norm_num))
    (Tile4.complete 5 (by norm_num))
    (Tile4.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem tile5 : Region 16 50 600 720 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  refine ⟨tilePrism (s := (800*L-600)/120) Tile5.cert 16 50 600 720 ?_ ?_ hj hg
    (Tile5.complete 0 (by norm_num))
    (Tile5.complete 1 (by norm_num))
    (Tile5.complete 2 (by norm_num))
    (Tile5.complete 3 (by norm_num))
    (Tile5.complete 4 (by norm_num))
    (Tile5.complete 5 (by norm_num))
    (Tile5.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem tile6 : Region 50 100 600 700 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  refine ⟨tilePrism (s := (800*L-600)/100) Tile6.cert 50 100 600 700 ?_ ?_ hj hg
    (Tile6.complete 0 (by norm_num))
    (Tile6.complete 1 (by norm_num))
    (Tile6.complete 2 (by norm_num))
    (Tile6.complete 3 (by norm_num))
    (Tile6.complete 4 (by norm_num))
    (Tile6.complete 5 (by norm_num))
    (Tile6.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem tile7 : Region 100 200 600 700 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  refine ⟨tilePrism (s := (800*L-600)/100) Tile7.cert 100 200 600 700 ?_ ?_ hj hg
    (Tile7.complete 0 (by norm_num))
    (Tile7.complete 1 (by norm_num))
    (Tile7.complete 2 (by norm_num))
    (Tile7.complete 3 (by norm_num))
    (Tile7.complete 4 (by norm_num))
    (Tile7.complete 5 (by norm_num))
    (Tile7.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

theorem band2 : Region 24 50 720 800 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  push_cast at l0 l1
  have hb := full Band2.frame ((800-800*L)/80) (by change 410 ≤ 439; norm_num)
    (by change 0 < 410; norm_num) Band2.axes Band2.same
  refine ⟨prism Band2.frame 24 50 720 hb ?_ ?_ hj hg
    (Band2.complete 0 (by norm_num))
    (Band2.complete 1 (by norm_num))
    (Band2.complete 2 (by norm_num))
    (Band2.complete 3 (by norm_num))
    (Band2.complete 4 (by norm_num))
    (Band2.complete 5 (by norm_num))
    (Band2.complete 6 (by norm_num))⟩
  · constructor <;> linarith
  · push_cast
    ring

end
end GlobalEnvZ.Priced.Face
