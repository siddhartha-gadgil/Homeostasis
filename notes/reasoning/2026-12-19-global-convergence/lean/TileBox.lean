import TileStep

namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section

variable {L J G s : ℝ}

def tileBox (p : Delivery.Family) (j k g f l t : ℕ) (hs : s ∈ Icc (0:ℝ) 1)
    (eq : L = (1-s)*((l:ℝ)/800)+s*((t:ℝ)/800))
    (hj : J ∈ Icc ((j:ℝ)/800) ((k:ℝ)/800)) (hg : G ∈ Icc ((g:ℝ)/800) ((f:ℝ)/800))
    (h : Direct p.data ⟨0,0,0,0,80000,0,0⟩ ⟨0,0,0,0,80000,0,0⟩)
    (q : Direct p.data ⟨0,0,0,0,0,80000,0⟩ ⟨0,0,0,0,0,80000,0⟩)
    (u : Direct p.data ⟨0,0,0,0,0,0,80000⟩ ⟨0,0,0,0,0,0,80000⟩)
    (a : tileCorner p j g l t) (b : tileCorner p j f l t) (c : tileCorner p k g l t) (d : tileCorner p k f l t) :
    Core L J G := by
  have bh := p.body hs
  refine ⟨_,bh,?_,?_,?_,?_⟩
  · convert (direct p hs h).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · convert (direct p hs q).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · convert (direct p hs u).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · have left := Dual.blend bh G hg (tilePoint p hs eq a) (tilePoint p hs eq b)
    have right := Dual.blend bh G hg (tilePoint p hs eq c) (tilePoint p hs eq d)
    rw [add_right_comm] at left right ⊢
    exact Dual.blend bh J hj left right

#print axioms tileBox
end
end GlobalEnvZ.Priced.Face
