import DeliveryField
import DeliveryCase0
import DeliveryCase1

namespace GlobalEnvZ.Priced.Delivery
open Nine Flow Set
noncomputable section

def drift (L J G I : ℝ) := B L + J • Z + G • P + I • U

structure Slow (L G : ℝ) where
  ball : Set X
  body : Body ball
  h : Safe ball H
  q : Safe ball Q
  u : Safe ball U
  z : Safe ball Z
  d : Safe ball D
  base : Safe ball (drift L 1 G 0)

variable {L G J I : ℝ}

def slowPiece (p : Family) (n : ℕ) (hL : L ∈ Icc (0:ℝ) 1)
    (hG : G ∈ Icc ((n:ℝ)/2) (((n:ℝ)+1)/2))
    (h : Checked p.data ⟨0,0,0,0,0,100,0⟩)
    (q : Checked p.data ⟨0,0,0,0,100,0,0⟩)
    (u : Checked p.data ⟨0,0,0,100,0,0,0⟩)
    (z : Checked p.data ⟨0,100,0,0,0,0,0⟩)
    (d : Checked p.data ⟨0,0,0,0,0,0,2⟩)
    (a : Checked p.data ⟨2,2,n,0,0,0,0⟩)
    (b : Checked p.data ⟨2,2,n+1,0,0,0,0⟩) : Slow L G := by
  refine ⟨_,p.body hL,?_,?_,?_,?_,?_,?_⟩
  · convert (p.safe hL h).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Rule.field]
    module
  · convert (p.safe hL q).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Rule.field]
    module
  · convert (p.safe hL u).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Rule.field]
    module
  · convert (p.safe hL z).scale (by norm_num : (0:ℝ) ≤ 1/100) using 1
    norm_num [Rule.field]
    module
  · convert (p.safe hL d).scale (by norm_num : (0:ℝ) ≤ 1/2) using 1
    norm_num [Rule.field]
    module
  · have ha : 0 ≤ ((n:ℝ)+1)/2-G := sub_nonneg.mpr hG.2
    have hb : 0 ≤ G-(n:ℝ)/2 := sub_nonneg.mpr hG.1
    convert Safe.add (p.body hL).cv ((p.safe hL a).scale ha) ((p.safe hL b).scale hb) using 1
    simp [drift,Rule.field]
    module

def slow (hL : L ∈ Icc (0:ℝ) 1) (hG : G ∈ Icc (0:ℝ) 1) : Slow L G := by
  by_cases h : G ≤ 1/2
  · exact slowPiece Case0.cert 0 hL (by simpa using And.intro hG.1 h)
      (Case0.complete 0 (by norm_num)) (Case0.complete 1 (by norm_num))
      (Case0.complete 2 (by norm_num)) (Case0.complete 3 (by norm_num))
      (Case0.complete 6 (by norm_num)) (Case0.complete 4 (by norm_num)) (Case0.complete 5 (by norm_num))
  · exact slowPiece Case1.cert 1 hL (by constructor <;> norm_num <;> linarith [hG.2])
      (Case1.complete 0 (by norm_num)) (Case1.complete 1 (by norm_num))
      (Case1.complete 2 (by norm_num)) (Case1.complete 3 (by norm_num))
      (Case1.complete 6 (by norm_num)) (Case1.complete 4 (by norm_num)) (Case1.complete 5 (by norm_num))

theorem Slow.safe (p : Slow L G) (hj : 1 ≤ J) (hi : 0 ≤ I) :
    Safe p.ball (drift L J G I) := by
  convert Safe.add p.body.cv (Safe.add p.body.cv p.base (p.z.scale (sub_nonneg.mpr hj)))
    (p.u.scale hi) using 1
  unfold drift
  module

#print axioms slow
#print axioms Slow.safe
end
end GlobalEnvZ.Priced.Delivery
