import FaceAxis
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section

def AxisRegion (a b c d : ℕ) :=
  ∀ L ∈ Icc ((c:ℝ)/800) ((d:ℝ)/800), ∀ J ∈ Icc ((a:ℝ)/800) ((b:ℝ)/800),
    ∀ G ∈ Icc (0:ℝ) J, ∃ p : Core L J G, Safe p.ball (-clear : X → X)

theorem axis1 : AxisRegion 16 50 0 200 := by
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
    (Tile1.complete 6 (by norm_num)),?_⟩
  · constructor <;> linarith
  · push_cast
    ring
  · exact axis_safe _ _ first_axis

theorem axis4 : AxisRegion 16 50 200 600 := by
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
    (Tile4.complete 6 (by norm_num)),?_⟩
  · constructor <;> linarith
  · push_cast
    ring
  · exact axis_safe _ _ fourth_axis

theorem axis5 : AxisRegion 16 50 600 720 := by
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
    (Tile5.complete 6 (by norm_num)),?_⟩
  · constructor <;> linarith
  · push_cast
    ring
  · exact axis_safe _ _ fifth_axis

theorem slow_axis {L G : ℝ} (hl : L ∈ Icc (0:ℝ) (3/4)) (hg : G ∈ Icc (0:ℝ) (1/50)) :
    ∃ p : Core L (1/50) G, Safe p.ball (-clear : X → X) := by
  obtain ⟨u,v⟩ := hl
  rcases le_total L (1/4) with h|h
  · exact axis1 L (by constructor <;> push_cast <;> linarith) _ (by norm_num) G hg
  exact axis4 L (by constructor <;> push_cast <;> linarith) _ (by norm_num) G hg

#print axioms slow_axis
end
end GlobalEnvZ.Priced.Face
