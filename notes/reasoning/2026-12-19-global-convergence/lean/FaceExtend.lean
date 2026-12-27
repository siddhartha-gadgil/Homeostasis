import FaceMerge
import FaceUnion

namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}


theorem tiny : Region 16 24 720 800 := by
  intro L hl J hj G hg
  obtain ⟨l0,l1⟩ := hl
  obtain ⟨j0,j1⟩ := hj
  obtain ⟨g0,g1⟩ := hg
  push_cast at l0 l1 j0 j1
  apply product <;> constructor <;> linarith

theorem extend_at {d : ℕ} (high : Cover 4) (r : Region 16 200 0 d)
    (hl : L ∈ Icc (0:ℝ) 1) (top : L ≤ (d:ℝ)/800) : CoverAt 50 L := by
  intro J hj G hg
  have ordered (j g : ℝ) (h : j ∈ Icc (1/50:ℝ) 1) (h' : g ∈ Icc (0:ℝ) j) :
      Nonempty (Core L j g) := by
    rcases le_total (1/4) j with big|low
    · exact high L hl j ⟨big,h.2⟩ g ⟨h'.1,h'.2.trans h.2⟩
    apply r L _ j _ g h'
    · exact ⟨by simpa using hl.1,top⟩
    · obtain ⟨u,_⟩ := h
      constructor <;> push_cast <;> linarith
  rcases le_total G J with le|le
  · exact ordered J G hj ⟨hg.1,le⟩
  obtain ⟨p⟩ := ordered G J ⟨hj.1.trans le,hg.2⟩ ⟨(by norm_num : (0:ℝ) ≤ 1/50).trans hj.1,le⟩
  exact ⟨p.swap (lt_of_lt_of_le (by norm_num) hj.1) le⟩

theorem extend (high : Cover 4) (r : Region 16 200 0 800) : Cover 50 :=
  fun _ hl => extend_at high r hl (by simpa using hl.2)

#print axioms tiny
#print axioms extend
end
end GlobalEnvZ.Priced.Face
