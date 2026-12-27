import TileBox
namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section
variable {L J G s : ℝ}


theorem triangle {S : Set X} (bh : Body S) {a b : ℝ}
    (hj : J ∈ Icc a b) (hg : G ∈ Icc (0:ℝ) J)
    (h₀ : Safe S (B L + a • Z + (0:ℝ) • P))
    (h₁ : Safe S (B L + a • Z + a • P))
    (h₂ : Safe S (B L + b • Z + (0:ℝ) • P))
    (h₃ : Safe S (B L + b • Z + b • P)) :
    Safe S (B L + J • Z + G • P) := by
  simp only [zero_smul,add_zero] at h₀ h₂
  rw [add_assoc,← smul_add] at h₁ h₃
  apply Dual.blend bh G hg
  · simpa using Dual.blend bh J hj h₀ h₂
  · rw [add_assoc,← smul_add]
    exact Dual.blend bh J hj h₁ h₃

def prism (p : Moving.Frame) (j k l : ℕ) (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1)
    (eq : L = 1-s+s*((l:ℝ)/800))
    (hj : J ∈ Icc ((j:ℝ)/800) ((k:ℝ)/800)) (hg : G ∈ Icc (0:ℝ) J)
    (h : Valid p ⟨0,0,0,0,80000,0,0⟩ ⟨0,0,0,0,80000,0,0⟩)
    (q : Valid p ⟨0,0,0,0,0,80000,0⟩ ⟨0,0,0,0,0,80000,0⟩)
    (u : Valid p ⟨0,0,0,0,0,0,80000⟩ ⟨0,0,0,0,0,0,80000⟩)
    (a : corner 800 p j 0 l) (b : corner 800 p j j l) (c : corner 800 p k 0 l) (d : corner 800 p k k l) :
    Core L J G := by
  have bh := Dual.body hb
  refine ⟨_,bh,?_,?_,?_,?_⟩
  · convert (safe hb hs h).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · convert (safe hb hs q).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · convert (safe hb hs u).scale (by norm_num : (0:ℝ) ≤ 1/80000) using 1
    norm_num [field]
    module
  · have left := point (.inr rfl) hb hs eq a
    have right := point (.inr rfl) hb hs eq c
    norm_num only [Nat.cast_zero,zero_div] at left right
    exact triangle bh hj hg left (point (.inr rfl) hb hs eq b) right (point (.inr rfl) hb hs eq d)

def tilePrism (p : Delivery.Family) (j k l t : ℕ) (hs : s ∈ Icc (0:ℝ) 1)
    (eq : L = (1-s)*((l:ℝ)/800)+s*((t:ℝ)/800))
    (hj : J ∈ Icc ((j:ℝ)/800) ((k:ℝ)/800)) (hg : G ∈ Icc (0:ℝ) J)
    (h : Direct p.data ⟨0,0,0,0,80000,0,0⟩ ⟨0,0,0,0,80000,0,0⟩)
    (q : Direct p.data ⟨0,0,0,0,0,80000,0⟩ ⟨0,0,0,0,0,80000,0⟩)
    (u : Direct p.data ⟨0,0,0,0,0,0,80000⟩ ⟨0,0,0,0,0,0,80000⟩)
    (a : tileCorner p j 0 l t) (b : tileCorner p j j l t) (c : tileCorner p k 0 l t) (d : tileCorner p k k l t) :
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
  · have left := tilePoint p hs eq a
    have right := tilePoint p hs eq c
    norm_num only [Nat.cast_zero,zero_div] at left right
    exact triangle bh hj hg left (tilePoint p hs eq b) right (tilePoint p hs eq d)

#print axioms prism
#print axioms tilePrism
end
end GlobalEnvZ.Priced.Face
