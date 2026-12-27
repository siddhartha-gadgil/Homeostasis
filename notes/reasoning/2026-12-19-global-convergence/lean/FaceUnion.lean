import FacePrism
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G : ℝ}


def Region (a b c d : ℕ) :=
  ∀ L ∈ Icc ((c:ℝ)/800) ((d:ℝ)/800), ∀ J ∈ Icc ((a:ℝ)/800) ((b:ℝ)/800),
    ∀ G ∈ Icc (0:ℝ) J, Nonempty (Core L J G)

theorem Region.joinL {a b c d e : ℕ} (left : Region a b c d) (right : Region a b d e) :
    Region a b c e := by
  intro L hl J hj G hg
  rcases le_total L ((d:ℝ)/800) with low|high
  · exact left L ⟨hl.1,low⟩ J hj G hg
  exact right L ⟨high,hl.2⟩ J hj G hg

theorem Region.joinJ {a b c d e : ℕ} (left : Region a b c d) (right : Region b e c d) :
    Region a e c d := by
  intro L hl J hj G hg
  rcases le_total J ((b:ℝ)/800) with low|high
  · exact left L hl J ⟨hj.1,low⟩ G hg
  exact right L hl J ⟨high,hj.2⟩ G hg

theorem Region.merge (one : Region 16 50 0 200) (two : Region 50 200 0 200)
    (three : Region 50 200 200 600) (four : Region 16 50 200 600)
    (five : Region 16 50 600 720) (six : Region 50 100 600 700)
    (seven : Region 100 200 600 700) (large : Region 100 200 700 800)
    (small : Region 24 50 720 800) (middle : Region 50 100 700 800)
    (tiny : Region 16 24 720 800) : Region 16 200 0 800 :=
  ((one.joinJ two).joinL (four.joinJ three)).joinL
    ((five.joinL (tiny.joinJ small)).joinJ
      ((six.joinJ seven).joinL (middle.joinJ large)))

#print axioms Region.merge
end
end GlobalEnvZ.Priced.Face
